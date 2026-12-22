"""Exercise the source and document checks in an independent checkout."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
import tempfile
import unittest

from check_papers import FURTHER_HEADING, check, check_tables, main

LEAN = """namespace Ripple.Example
noncomputable section
/-
  /- theorem exactName' : True := trivial -/
-/
@[simp,
  example [1, 2]]
protected theorem /- comment -/
    exactName' : True := trivial
def mentioned : String := "theorem exactName' : True"
-- theorem exactName' : True
theorem exactName'' : True := trivial
end
end Ripple.Example
theorem _root_.rootExample : True := trivial
"""


def row(name, path="Ripple/Example.lean", line=9, title="A result"):
    return f"| [`{name}`]({path}#L{line}) | {title} |"


def further_section(*links):
    return "\n".join(["", FURTHER_HEADING, "", *(f"- An example. {link}" for link in links)])


class SyntheticLinks(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        (self.root / "Ripple").mkdir()
        (self.root / "Ripple/Example.lean").write_text(LEAN, encoding="utf-8")
        self.valid_name = "Ripple.Example.exactName'"

    def test_split_command_and_root_declarations(self):
        markdown = "\n".join([row(self.valid_name), row("rootExample", line=15)])
        self.assertEqual(check(markdown, self.root, 2), [])

    def test_stale_anchor_string_comment_and_apostrophe_boundaries(self):
        for line in [3, 4, 7, 8, 10, 11, 12]:
            with self.subTest(line=line):
                problem, = check(row(self.valid_name, line=line), self.root, 1)
                self.assertIn("Correct line in this file: 9", problem)
        problem, = check(row("Ripple.Example.exactName"), self.root, 1)
        self.assertIn("found Ripple.Example.exactName'", problem)

    def test_wrong_namespace_and_missing_line(self):
        wrong, = check(row("Ripple.Other.exactName'"), self.root, 1)
        self.assertIn("expected Ripple.Other.exactName', found Ripple.Example.exactName'", wrong)
        missing, = check(row(self.valid_name, line=99), self.root, 1)
        self.assertIn("anchor is out of range", missing)

    def test_duplicates_and_link_boundaries(self):
        markdown = "\n".join([row(self.valid_name), row(self.valid_name)])
        problems = check(markdown, self.root, 2)
        self.assertTrue(any("duplicate declaration" in problem for problem in problems))
        self.assertTrue(any("duplicate anchor" in problem for problem in problems))
        for path in ["Shared/Example.lean", "Ripple/../Shared/Example.lean", "https://example.test/Example.lean"]:
            with self.subTest(path=path):
                problems = check(row(self.valid_name, path=path), self.root, 1)
                self.assertTrue(any("expected a relative" in problem for problem in problems))

    def test_further_links_with_and_without_line_anchor(self):
        markdown = row("rootExample", line=15) + further_section(
            "[`Ripple.Example.exactName'`](Ripple/Example.lean#L9)",
            "[`Ripple.Example.exactName''`](Ripple/Example.lean)",
        )
        self.assertEqual(check(markdown, self.root, 1), [])

    def test_further_links_require_exact_location_or_module_membership(self):
        markdown = further_section(
            "[`Ripple.Example.exactName'`](Ripple/Example.lean#L12)",
            "[`Ripple.Other.exactName''`](Ripple/Example.lean)",
            "[`Ripple.Example.absent`](Ripple/Missing.lean)",
            "[`Ripple.Example.invalid`](Ripple/../Shared/Example.lean)",
        )
        problems = check(markdown, self.root, 0)
        self.assertEqual(len(problems), 4)
        for expected in ("Correct line in this file: 9", "missing declaration Ripple.Other.exactName''",
                         "cannot read Lean declarations", "expected a relative"):
            self.assertTrue(any(expected in problem for problem in problems), problems)

    def test_further_links_are_checked_only_in_visible_section(self):
        incorrect = "[`Ripple.Absent`](Ripple/Missing.lean)"
        markdown = further_section() + f"\n<!-- {incorrect} -->\n```\n{incorrect}\n```"
        markdown += f"\n## Appendix\n{incorrect}\n"
        self.assertEqual(check(markdown, self.root, 0), [])


def sample_catalog():
    return "\n".join([
        "# The theorem guide",
        "**3 selected declarations in 1 module** across 3 groups.",
        "See [details](#appendix) or [this group](#source-rational).",
        "## Suggested starting points",
        "| Topic | Groups | Results |",
        "| --- | ---: | ---: |",
        "| [Part A](#topic-a) | 2 | 2 |",
        "| [Part B](#topic-b) | 1 | 1 |",
        "",
        '<a id="topic-a"></a>',
        "",
        "## Part A",
        '<a id="source-rational"></a>',
        "",
        "### Coefficients",
        row("Ripple.Example.exactName'"),
        '<a id="source-fields"></a>',
        "### Fields",
        row("Ripple.Example.exactName''", line=12),
        '<a id="topic-b"></a>',
        "## Part B",
        '<a id="source-structure"></a>',
        "### Structure",
        row("rootExample", line=15),
        "## Appendix",
        "[More](PAPERS.md#topic-a).",
    ])


class CatalogTables(unittest.TestCase):
    def check(self, markdown):
        return check_tables(markdown, expected_count=3, expected_modules=1, expected_groups=3)

    def test_counts_and_anchors_without_fixed_headings(self):
        self.assertEqual(self.check(sample_catalog()), [])
        fenced = '\n~~~markdown\n<a id="topic-a"></a>\n[ignored](#unknown)\n~~~\n'
        self.assertEqual(self.check(sample_catalog() + fenced), [])

    def test_further_section_preserves_catalog_totals_and_navigation(self):
        markdown = sample_catalog().replace(
            "See [details]", "See [Further results](#further-results-in-the-libraries) or [details]"
        )
        markdown += further_section("[`Ripple.Example.related`](Ripple/Other.lean)")
        self.assertEqual(self.check(markdown), [])

    def test_commented_out_source_does_not_supply_rows_or_anchors(self):
        text = sample_catalog().replace('<a id="source-rational"></a>', '<!--\n<a id="source-rational"></a>')
        text = text.replace('<a id="source-fields"></a>', '-->\n<a id="source-fields"></a>')
        errors = self.check(text)
        self.assertTrue(any("expected 3 declarations, found 2" in p for p in errors))
        self.assertTrue(any("unresolved internal fragment #source-rational" in p for p in errors))

    def test_topic_counts_checked_individually(self):
        text = sample_catalog().replace("#topic-a) | 2 | 2", "#topic-a) | 1 | 1")
        text = text.replace("#topic-b) | 1 | 1", "#topic-b) | 2 | 2")
        problems = self.check(text)
        self.assertEqual(len(problems), 2)
        self.assertTrue(any("#topic-a displays 1 groups and 1 results but has 2 groups and 2 results" in p
                            for p in problems))
        self.assertTrue(any("#topic-b displays 2 groups and 2 results but has 1 groups and 1 results" in p
                            for p in problems))

    def test_topic_missing_and_route_to_missing_topic(self):
        text = sample_catalog().replace("| [Part B](#topic-b) | 1 | 1 |\n", "")
        self.assertTrue(any("#topic-b is missing from the reading routes" in p for p in self.check(text)))
        extra = "| [Extra](#topic-extra) | 1 | 1 |\n"
        text = sample_catalog().replace('\n<a id="topic-a">', extra + '\n<a id="topic-a">', 1)
        self.assertTrue(any("reading route #topic-extra has no topic section" in p for p in self.check(text)))

    def test_missing_group_is_detected_even_with_all_declarations(self):
        text = sample_catalog().replace('<a id="source-fields"></a>\n### Fields\n', "")
        problems = self.check(text)
        self.assertTrue(any("expected 3 groups, found 2" in p for p in problems))
        self.assertTrue(any("#topic-a displays 2 groups and 2 results but has 1 groups and 2 results" in p
                            for p in problems))

    def test_empty_group_and_wrong_scope(self):
        text = sample_catalog().replace(row("rootExample", line=15) + "\n", "")
        self.assertTrue(any("empty source group #source-structure" in p for p in self.check(text)))
        text = sample_catalog().replace('<a id="source-structure"></a>\n', "")
        errors = self.check(text)
        self.assertTrue(any("missing a source anchor" in p for p in errors))
        self.assertTrue(any("declaration row is outside a source group" in p for p in errors))

    def test_duplicate_anchor_and_unresolved_fragments(self):
        text = sample_catalog() + '\n<a id="source-fields"></a>\n<a id="appendix"></a>'
        text = text.replace("[More](PAPERS.md#topic-a)", "[More](PAPERS.md#gone)")
        errors = self.check(text)
        for expected in ("duplicate document anchor #source-fields", "duplicate document anchor #appendix",
                         "unresolved internal fragment #gone"):
            self.assertTrue(any(expected in p for p in errors), errors)

    def test_introduction_figures(self):
        text = sample_catalog().replace("3 selected declarations in 1 module", "2 selected declarations in 3 modules")
        text = text.replace("across 3 groups", "across 7 groups")
        problems = self.check(text)
        self.assertEqual(len(problems), 3)
        for label in ("declarations", "modules", "groups"):
            self.assertTrue(any(f"{label}, found" in problem for problem in problems))


class PortableCommand(unittest.TestCase):
    def test_complete_repository_and_stale_table(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Ripple").mkdir()
            entries = []
            for module in range(130):
                commands = [f"namespace Ripple.M{module}"]
                for j in range(2 if module < 68 else 1):
                    commands.append(f"theorem z{j} : True := trivial")
                    entries.append(row(f"Ripple.M{module}.z{j}", f"Ripple/M{module}.lean", line=len(commands)))
                commands.append(f"end Ripple.M{module}")
                (root / f"Ripple/M{module}.lean").write_text("\n".join(commands), encoding="utf-8")
            lines = [
                "# An independently generated test document",
                "198 declarations in 130 modules across 44 groups.",
                "| Topic | Groups | Results |",
                "| --- | ---: | ---: |",
                "| [Everything](#topic-all) | 44 | 198 |",
                "",
                '<a id="topic-all"></a>',
                "## Everything",
            ]
            for group in range(44):
                lines.extend([f'<a id="source-{group}"></a>', f"### Group {group}", *entries[group::44]])
            paper = root / "PAPERS.md"
            paper.write_text("\n".join(lines), encoding="utf-8")
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(main([str(root)]), 0)
            self.assertIn("198 declaration links, 130 modules and 44 groups", out.getvalue())
            paper.write_text(paper.read_text().replace("| 44 | 198 |", "| 43 | 198 |"), encoding="utf-8")
            with redirect_stderr(StringIO()) as err:
                self.assertEqual(main([str(root)]), 1)
            self.assertIn("#topic-all displays 43 groups", err.getvalue())


if __name__ == "__main__":
    unittest.main()
