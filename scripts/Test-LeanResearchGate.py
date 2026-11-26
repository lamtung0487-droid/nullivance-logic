"""Negative controls for inventory and execution checks; no external downloads."""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('gate', Path(__file__).with_name('Verify-LeanResearch.py'))
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


class Controls(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.lean = self.root/'Nullivance'
        (self.lean/'Nullivance').mkdir(parents=True)
        self.put('Nullivance.lean', 'import Nullivance.A\n')
        self.put('Nullivance/A.lean', '/- nested /- sorry -/ admit -/\n')
        self.put('ResearchValidation.lean', 'import Nullivance\n')
        self.put('RecognitionValidation.lean', 'import Nullivance\n')
        self.put('LibraryTrustValidation.lean', 'import Nullivance\n')

    def put(self, name, body):
        (self.lean/name).write_text(body, encoding='utf-8')

    def test_covers_transitive_imports_and_discovers_audits(self):
        self.put('Nullivance/A.lean', 'import Nullivance.B\n')
        self.put('Nullivance/B.lean', '')
        self.put('NewAudit.lean', '')
        inv = gate.inventory(self.root)
        self.assertEqual(len(inv['modules']), 2)
        self.assertIn('NewAudit.lean', inv['audits'])

    def test_unimported_module_rejected(self):
        self.put('Nullivance/B.lean', '')
        with self.assertRaisesRegex(ValueError, 'Outside default'): gate.inventory(self.root)

    def test_comment_is_not_import(self):
        self.put('Nullivance.lean', '/- import Nullivance.A -/\n')
        with self.assertRaisesRegex(ValueError, 'Outside default'): gate.inventory(self.root)

    def test_placeholder_rejected(self):
        self.put('ResearchValidation.lean', 'example : True := by sorry\n')
        with self.assertRaisesRegex(ValueError, 'placeholder'): gate.inventory(self.root)

    def test_required_audit_missing(self):
        (self.lean/'RecognitionValidation.lean').unlink()
        with self.assertRaisesRegex(ValueError, 'required audit'): gate.inventory(self.root)

    def test_hash_detects_mutation(self):
        before = gate.hashes(self.root)
        self.put('Nullivance/A.lean', '-- changed\n')
        self.assertNotEqual(before, gate.hashes(self.root))

    def test_compiled_audit_cannot_disappear(self):
        (self.lean/'LibraryTrustValidation.lean').unlink()
        with self.assertRaisesRegex(ValueError, 'required audit'): gate.inventory(self.root)

    def test_compiled_native_edges_fail_closed(self):
        header = 'library theorems/axiom declarations checked: 2\n'
        row = 'library-native: example allowed\n'
        self.assertEqual(gate.library_report(header+row,'example allowed\n')['native_edges'], 1)
        for invalid in (row, header, header+row+row, header+row.replace('example','other'),
                        header+row.replace('allowed','new')):
            with self.assertRaises(RuntimeError): gate.library_report(invalid, 'example allowed\n')

    def test_project_axiom(self):
        self.put('Nullivance/A.lean', 'axiom extra : True\n')
        with self.assertRaisesRegex(ValueError, 'axiom declaration'):
            gate.inventory(self.root)
        self.put('Nullivance/A.lean', '-- axiom extra : True\n#print axioms Nat.add\n')
        gate.inventory(self.root)

    def test_mixed_native_report(self):
        name = min(gate.NATIVE)
        self.assertEqual(gate.checked_dependencies(f'depends on axioms: [{name}]'), [name])
        for tail in [',\n Extra]', '._extra]', '']:
            with self.assertRaises(RuntimeError):
                gate.checked_dependencies(f'depends on axioms: [{name}{tail}')

    def test_bad_command_and_sorry_axiom_fail(self):
        for code in ['raise SystemExit(7)', 'print("depends on axioms: [sorryAx]")']:
            with self.assertRaises(RuntimeError):
                gate.execute([sys.executable,'-c',code], self.root, self.root/'test.log')


if __name__ == '__main__': unittest.main()
