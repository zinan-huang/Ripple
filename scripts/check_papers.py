#!/usr/bin/env python3
"""Check the PAPERS.md tables, navigation and local Lean declaration links."""

from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import sys
from unicodedata import category
from urllib.parse import unquote

EXPECTED_COUNT = 198
EXPECTED_MODULES = 130
EXPECTED_GROUPS = 44
PART = r"[^\W\d][\w'!?]*"
NAME = rf"{PART}(?:\.{PART})*"
CATALOG_NAME = re.compile(NAME)
LEAN_PATH = r"(?P<path>(?:Ripple|Tri)/(?:[\w'-]+/)*[\w'-]+\.lean)"
LINE_ANCHOR = r"#L(?P<line>[1-9][0-9]*)"
LINK = re.compile(LEAN_PATH + LINE_ANCHOR)
FURTHER_LINK = re.compile(LEAN_PATH + rf"(?:{LINE_ANCHOR})?")
CODE_LINK = re.compile(r"(?<!\\)\[`(?P<name>[^`]+)`\]\((?P<link>[^)]*)\)")
FURTHER_HEADING = "## Further results in the libraries"
ROW = re.compile(
    r"^\s*\|\s*\[`(?P<name>[^`]+)`\]\((?P<link>[^)]+)\)\s*\|"
    r"\s*(?P<title>(?:\\.|[^|\\])+?)\s*\|\s*$"
)
ROW_START = re.compile(r"^\s*\|\s*(?:\[\s*`|\[?\s*`?(?:Ripple|Tri)\.)")
COMMENT_OR_LITERAL = re.compile(r"""/-|--|"(?:\\[\s\S]|[^"\\])*"|(?<![\w'])'(?:\\.|[^'\\\n])'|«[^»]*»""")
BLOCK_DELIMITER = re.compile(r"/-|-/")
ATTRIBUTE_BRACKET = re.compile(r"[\[\]]")
DECLARATION = r"theorem|lemma|def|abbrev|opaque|axiom|instance|structure|class|inductive|coinductive"
MODIFIER = r"private|protected|noncomputable|unsafe|partial|nonrec|local|scoped"
COMMAND = re.compile(
    rf"^[ \t]*(?:(?:open[ \t]+[^\n]+?[ \t]+in|set_option[ \t]+[^\n]+?[ \t]+in)\s+)*"
    rf"(?:(?:{MODIFIER})\s+)*(?:"
    rf"(?P<declaration>{DECLARATION})\s+(?P<name>{NAME})(?=[\s\[(:{{⦃]|$)"
    rf"|namespace\s+(?P<namespace>{NAME})(?=\s|$)"
    rf"|(?P<section>section)\b|(?P<end>end)(?=[ \t\n]|$))",
    flags=re.MULTILINE,
)


ANCHOR = re.compile(r"""<a\s+id\s*=\s*(["'])([^"'<>\s]+)\1\s*>\s*</a>""", re.IGNORECASE)
HEADING = re.compile(r"^ {0,3}(#{1,6})[ \t]+(.+?)(?:[ \t]+#+[ \t]*)?$")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
INLINE_CODE = re.compile(r"(?<!`)(`+)(?!`).*?(?<!`)\1(?!`)")
ROUTE_HEADER = re.compile(r"^\s*\|\s*Topic\s*\|\s*Groups\s*\|\s*Results\s*\|\s*$", re.IGNORECASE)
ROUTE_SEPARATOR = re.compile(r"^\s*\|(?:\s*:?-{3,}:?\s*\|){3}\s*$")
ROUTE_ROW = re.compile(
    r"^\s*\|\s*\[[^\]]+\]\(#(topic-[\w-]+)\)\s*\|\s*([0-9]+)\s*\|\s*([0-9]+)\s*\|\s*$"
)
FRAGMENT_LINK = re.compile(
    r"""(?<!\\)\]\(\s*<?(?:\./)?(?:PAPERS\.md)?#([^\s<>)]+)>?(?=[\s)])"""
    r"""|\bhref\s*=\s*["'](?:\./)?(?:PAPERS\.md)?#([^"'\s]+)["']"""
)
NUMBER = r"([0-9]+(?:,[0-9]{3})*)"


@dataclass(frozen=True)
class Location:
    row: int
    name: str
    path: str
    line: int | None


def mask(start, end, text):
    """Replace source text with spaces while retaining original line breaks."""
    return re.sub(r"[^\n]", " ", text[start:end])


def without_comments_and_literals(text):
    blocks = []
    copied = 0
    while True:
        match = COMMENT_OR_LITERAL.search(text, copied)
        if not match:
            blocks.append(text[copied:])
            return "".join(blocks)
        begin, end = match.span()
        token = match.group()
        if token == "--":
            newline = text.find("\n", end)
            end = newline if newline != -1 else len(text)
        elif token == "/-":
            depth = 1
            for delimiter in BLOCK_DELIMITER.finditer(text, end):
                depth += 1 if delimiter.group() == "/-" else -1
                if depth == 0:
                    end = delimiter.end()
                    break
            if depth:
                raise ValueError(f"unterminated block comment at line {text.count(chr(10), 0, begin) + 1}")
        elif token.startswith("«"):
            # Keep a delimiter so adjacent text cannot look like part of a command name.
            blocks.extend([text[copied:begin], "#" + mask(begin + 1, end, text)])
            copied = end
            continue
        blocks.extend([text[copied:begin], mask(begin, end, text)])
        copied = end


def without_attributes(text):
    blocks = []
    copied = 0
    while True:
        start = text.find("@[", copied)
        if start < 0:
            blocks.append(text[copied:])
            return "".join(blocks)
        depth = 1
        for match in ATTRIBUTE_BRACKET.finditer(text, start + 2):
            depth += 1 if match.group() == "[" else -1
            if not depth:
                break
        if depth:
            raise ValueError(f"unterminated declaration attribute at line {text.count(chr(10), 0, start) + 1}")
        end = match.end()
        blocks.extend([text[copied:start], mask(start, end, text)])
        copied = end


def source_declarations(text):
    """Return names by the line containing their declaration identifier."""
    code = without_attributes(without_comments_and_literals(text))
    newlines = [match.start() for match in re.finditer("\n", code)]
    scopes = []
    declarations = defaultdict(list)
    for command in COMMAND.finditer(code):
        if command["namespace"]:
            scopes.append(command["namespace"])
        elif command["section"]:
            scopes.append("")
        elif command["end"]:
            if scopes:
                scopes.pop()
        else:
            local = command["name"]
            if local.startswith("_root_."):
                full_name = local[len("_root_."):]
            else:
                full_name = ".".join([*(scope for scope in scopes if scope), local])
            line = bisect_right(newlines, command.start("name")) + 1
            declarations[line].append(full_name)
    return len(text.splitlines()), declarations


def markdown_lines(markdown):
    """Keep line numbers while omitting fenced examples and hidden HTML comments."""
    fence, in_comment = None, False
    for number, line in enumerate(markdown.splitlines(), 1):
        marker = FENCE.match(line)
        if fence is not None:
            if marker and marker[1].startswith(fence) and not marker[2].strip():
                fence = None
            continue
        if marker and not in_comment:
            fence = marker[1]
            continue
        if not in_comment and "<!--" not in line:
            yield number, line
            continue
        code_free = INLINE_CODE.sub(lambda match: " " * len(match[0]), line)
        cursor, visible = 0, []
        while cursor < len(line):
            if in_comment:
                end = line.find("-->", cursor)
                if end == -1:
                    break
                in_comment, cursor = False, end + 3
            else:
                start = code_free.find("<!--", cursor)
                if start == -1:
                    visible.append(line[cursor:])
                    break
                visible.append(line[cursor:start])
                in_comment, cursor = True, start + 4
        yield number, "".join(visible)


def catalog_rows(markdown):
    rows = []
    problems = []
    for number, text in markdown_lines(markdown):
        if not ROW_START.match(text):
            continue
        row = ROW.fullmatch(text)
        if not row or not row["title"].strip():
            problems.append(f"PAPERS.md:{number}: invalid declaration row")
        elif not CATALOG_NAME.fullmatch(row["name"]):
            problems.append(f"PAPERS.md:{number}: invalid qualified declaration name {row['name']!r}")
        else:
            target = LINK.fullmatch(row["link"])
            if not target:
                problems.append(f"PAPERS.md:{number}: expected a relative Ripple/ or Tri/ .lean path with a single #L anchor")
            else:
                rows.append(Location(number, row["name"], target["path"], int(target["line"])))
    return rows, problems


def further_links(markdown):
    """Read declaration links from the further results section."""
    links = []
    problems = []
    in_section = False
    for number, text in markdown_lines(markdown):
        heading = HEADING.fullmatch(text)
        if heading and len(heading[1]) <= 2:
            in_section = text.strip() == FURTHER_HEADING
        if not in_section:
            continue
        for match in CODE_LINK.finditer(text):
            target = FURTHER_LINK.fullmatch(match["link"])
            name = match["name"]
            if not CATALOG_NAME.fullmatch(name):
                problems.append(f"PAPERS.md:{number}: invalid declaration name {name!r}")
            elif not target:
                problems.append(f"PAPERS.md:{number}: expected a relative Ripple/ or Tri/ .lean path"
                                " with an optional single #L anchor")
            else:
                line = int(target["line"]) if target["line"] else None
                links.append(Location(number, name, target["path"], line))
    return links, problems


def check(markdown, root, expected_count=EXPECTED_COUNT):
    """Return diagnostics for the supplied catalog and a checkout root."""
    rows, problems = catalog_rows(markdown)
    links, link_problems = further_links(markdown)
    problems.extend(link_problems)
    root = root.resolve()
    if len(rows) != expected_count:
        problems.append(f"PAPERS.md: expected {expected_count} declaration rows, found {len(rows)}")
    names = {}
    anchors = {}
    modules = {}
    for row in (*rows, *links):
        label = f"PAPERS.md:{row.row}: {row.path}"
        if row.line is not None:
            label += f"#L{row.line}"
        if row.name in names:
            problems.append(f"{label}: duplicate declaration {row.name} from PAPERS.md:{names[row.name]}")
        names.setdefault(row.name, row.row)
        if row.line is not None:
            anchor = (row.path, row.line)
            if anchor in anchors:
                problems.append(f"{label}: duplicate anchor from PAPERS.md:{anchors[anchor]}")
            anchors.setdefault(anchor, row.row)
        if row.path not in modules:
            path = root / row.path
            try:
                if path.resolve() != path:
                    raise ValueError("linked files and directories are not canonical source paths")
                modules[row.path] = source_declarations(path.read_text(encoding="utf-8"))
            except (OSError, RuntimeError, UnicodeError, ValueError) as error:
                modules[row.path] = str(error)
        module = modules[row.path]
        if isinstance(module, str):
            problems.append(f"{label}: cannot read Lean declarations ({module})")
            continue
        line_count, declarations = module
        if row.line is None:
            if not any(row.name in found for found in declarations.values()):
                problems.append(f"{label}: missing declaration {row.name}")
            continue
        if row.line > line_count:
            problems.append(f"{label}: anchor is out of range (file has {line_count} lines)")
            continue
        found = declarations.get(row.line, [])
        if found == [row.name]:
            continue
        actual = ", ".join(found) if found else "no declaration name"
        expected_lines = [str(n) for n, line_names in declarations.items() if row.name in line_names]
        hint = f". Correct line in this file: {', '.join(expected_lines)}" if expected_lines else ""
        problems.append(f"{label}: expected {row.name}, found {actual}{hint}")
    return problems


def heading_slug(text):
    text = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"<[^>]+>", "", text)
    return "".join("-" if ch.isspace() else ch for ch in text.strip().lower()
                   if ch.isspace() or ch in "-_" or category(ch)[0] in "LMN")


def anchors_and_scopes(lines, problems):
    """Find fragment destinations and associate explicit topic and source IDs with headings."""
    anchors, scopes, heading_ids = {}, {}, set()
    following = {a: (b, text) for (a, _), (b, text) in zip(lines, lines[1:])}
    for number, text in lines:
        visible = INLINE_CODE.sub("", text)
        for match in ANCHOR.finditer(visible):
            anchor = match[2]
            if anchor in anchors:
                problems.append(f"PAPERS.md:{number}: duplicate document anchor #{anchor} from line {anchors[anchor]}")
            anchors.setdefault(anchor, number)
            prefix, _, suffix = anchor.partition("-")
            if not suffix or prefix not in {"topic", "source"}:
                continue
            next_number, next_text = following.get(number, (number, ""))
            heading = HEADING.fullmatch(next_text)
            level = 2 if prefix == "topic" else 3
            if match[0] != visible.strip() or not heading or len(heading[1]) != level:
                problems.append(f"PAPERS.md:{number}: #{anchor} must directly precede a level-{level} heading")
            else:
                scopes[next_number] = anchor
        heading = HEADING.fullmatch(text)
        if heading:
            base = heading_slug(heading[2])
            if not base:
                continue
            slug, suffix = base, 1
            while slug in heading_ids:
                slug = f"{base}-{suffix}"
                suffix += 1
            heading_ids.add(slug)
            if slug in anchors:
                problems.append(f"PAPERS.md:{number}: duplicate document anchor #{slug} from line {anchors[slug]}")
            anchors.setdefault(slug, number)
    return anchors, scopes


def read_routes(lines, problems):
    tables = [i for i, (_, text) in enumerate(lines) if ROUTE_HEADER.fullmatch(text)]
    if len(tables) != 1:
        problems.append(f"PAPERS.md: expected one Topic / Groups / Results table, found {len(tables)}")
    if not tables:
        return {}, len(lines)
    first = tables[0]
    next_row = first + 1
    if next_row >= len(lines) or not ROUTE_SEPARATOR.fullmatch(lines[next_row][1]):
        problems.append(f"PAPERS.md:{lines[first][0]}: missing reading routes table separator")
    else:
        next_row += 1
    routes = {}
    for number, text in lines[next_row:]:
        if not text.lstrip().startswith("|"):
            break
        row = ROUTE_ROW.fullmatch(text)
        if not row:
            problems.append(f"PAPERS.md:{number}: invalid reading routes row")
            continue
        topic, groups, results = row.groups()
        if topic in routes:
            problems.append(f"PAPERS.md:{number}: repeated reading route #{topic}")
        routes.setdefault(topic, (number, int(groups), int(results)))
    return routes, first


def topic_counts(lines, scopes, result_rows, problems):
    topics, groups = {}, {}
    topic, group = None, None
    for number, text in lines:
        heading = HEADING.fullmatch(text)
        if heading:
            level = len(heading[1])
            if level <= 2:
                topic, group = scopes.get(number), None
                if topic:
                    topics.setdefault(topic, [])
            elif level == 3:
                group = scopes.get(number)
                if group and not topic:
                    problems.append(f"PAPERS.md:{number}: #{group} is outside a topic")
                    group = None
                elif topic and not group:
                    problems.append(f"PAPERS.md:{number}: group heading in #{topic} is missing a source anchor")
                elif group:
                    topics[topic].append(group)
                    groups.setdefault(group, [])
        if number in result_rows:
            if not group:
                problems.append(f"PAPERS.md:{number}: declaration row is outside a source group")
            else:
                groups[group].append(result_rows[number])
    for group, rows in groups.items():
        if not rows:
            problems.append(f"PAPERS.md: empty source group #{group}")
    for topic, members in topics.items():
        if not members:
            problems.append(f"PAPERS.md: empty topic #{topic}")
    return {topic: (len(members), sum(len(groups[group]) for group in members))
            for topic, members in topics.items()}, len(groups)


def check_tables(markdown, *, expected_count=EXPECTED_COUNT, expected_modules=EXPECTED_MODULES,
                 expected_groups=EXPECTED_GROUPS):
    """Check the published document's numerical claims and navigation against its content."""
    rows, problems = catalog_rows(markdown)
    lines = list(markdown_lines(markdown))
    anchors, scopes = anchors_and_scopes([(n, text) for n, text in lines if text.strip()], problems)
    routes, first = read_routes(lines, problems)
    topics, group_count = topic_counts(lines, scopes, {row.row: row for row in rows}, problems)
    for topic in sorted(topics.keys() - routes.keys()):
        problems.append(f"PAPERS.md: #{topic} is missing from the reading routes")
    for topic, (number, groups, results) in routes.items():
        actual = topics.get(topic)
        if actual is None:
            problems.append(f"PAPERS.md:{number}: reading route #{topic} has no topic section")
        elif actual != (groups, results):
            problems.append(f"PAPERS.md:{number}: #{topic} displays {groups} groups and {results} results"
                            f" but has {actual[0]} groups and {actual[1]} results")
    for number, text in lines:
        for match in FRAGMENT_LINK.finditer(INLINE_CODE.sub("", text)):
            fragment = match[1] or match[2]
            try:
                destination = unquote(fragment, errors="strict")
            except UnicodeError:
                destination = ""
            if destination not in anchors:
                problems.append(f"PAPERS.md:{number}: unresolved internal fragment #{fragment}")
    introduction = "\n".join(text for _, text in lines[:first])
    for label, words, count, expected in (
        ("declaration", "(?:selected\\s+)?declarations?", len(rows), expected_count),
        ("module", "modules?", len({row.path for row in rows}), expected_modules),
        ("group", "groups?", group_count, expected_groups),
    ):
        displays = re.findall(rf"\b{NUMBER}\s+{words}\b", introduction, flags=re.IGNORECASE)
        numbers = [int(value.replace(",", "")) for value in displays]
        if numbers != [count]:
            problems.append(f"PAPERS.md: expected the introduction to display {count} {label}s, found {numbers}")
        if count != expected:
            problems.append(f"PAPERS.md: expected {expected} {label}s, found {count}")
    return problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", metavar="REPOSITORY", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent.parent)
    root = parser.parse_args(argv).repository
    try:
        markdown = (root / "PAPERS.md").read_text(encoding="utf-8")
    except (OSError, UnicodeError) as error:
        print(f"PAPERS.md: {error}", file=sys.stderr)
        return 1
    problems = list(dict.fromkeys([*check(markdown, root), *check_tables(markdown)]))
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    print(f"Validated {EXPECTED_COUNT} declaration links, {EXPECTED_MODULES} modules and {EXPECTED_GROUPS} groups in PAPERS.md.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
