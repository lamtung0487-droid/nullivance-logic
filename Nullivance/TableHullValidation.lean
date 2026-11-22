import Nullivance.RecognitionTableImport
open Nullivance.Syntax Nullivance.Semantics Nullivance.Recognition.TableHull Nullivance.Recognition.TableImport

#print axioms column_bounds
#print axioms build_cost
#print axioms bounds
#print axioms encloses
#print axioms least
#print axioms domain_iff
#print axioms execute_spec
#print axioms work_ok
#print axioms total_ok
#print axioms total_bound
#print axioms input_cell
#print axioms work_bad_width
#print axioms work_bad_value

private def one (x y : ℚ) : Raw := #[(x,y)]
private def crossing := [one 0 1,one 1 0]
private def inner := [one 0 1,one (1/4) (3/4)]
-- Executable regressions in addition to the general proofs printed above.
#guard (spanAt (build 1 (one 0 1) [one (1/4) (3/4)]) 0) == ((0,3/4),(1/4,1))
#guard (execute (1/4) 1 inner).1 == .checked (.exactRows 0 1)
#guard (execute (1/2) 1 crossing).1 == .checked (.separator .Tpos (.disj (.neg (.atom 0)) (.atom 0)))
#guard (execute (1/2) 1 [one 0 0,one 1 0,one 0 1]).1 == .checked (.separator .Tneg (.conj (.neg (.atom 0)) (.atom 0)))
#guard (execute 1 1 [one 1 0,one 1 0]).1 == .checked (.exactRows 0 0)
#guard total (execute (1/2) 1 crossing) == 48
#guard (execute 1 2 [one 1 0]).1 == .badWidth
#guard (execute 1 1 [one 0 0,#[(0,0),(1,1)]]).1 == .badWidth
#guard (execute 1 1 [one 0 0,one (3/2) 0]).1 == .badValue
#guard (execute 1 1 [one 0 (-1)]).1 == .badValue
#guard total (execute 1 4 []) == 1
#guard (execute 1 0 [#[],#[]]).1 == .checked (.exactRows 0 0)
#guard total (execute 1 0 [#[],#[]]) == 5
