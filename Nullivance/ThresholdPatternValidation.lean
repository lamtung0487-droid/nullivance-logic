import Nullivance.RecognitionPatternChecker
open Nullivance.Recognition.ThresholdPatterns Nullivance.Recognition.PatternChecker
open Nullivance.Syntax Nullivance.Semantics
#print axioms exact_iff_patterns
#print axioms test_spec
#print axioms test_uses
#print axioms mem_lits
#print axioms bit_spec
#print axioms prepare_spec
#print axioms probe_spec
#print axioms scan_spec
#print axioms lookup_spec
#print axioms lookup_match
#print axioms run_cost
#print axioms run_cost_bound
#print axioms run_accepts
#print axioms run_exact_iff
#print axioms run_valid

private def constRow (x y : ℚ) : Row := fun _ => (x,y)

-- Both rational corners absent yet their bit patterns occur (including equality).
example : (run (1/4) [0] (constRow 0 (3/4)) (constRow (1/4) 1)
    [constRow 0 1,constRow (1/4) (3/4)]).1 = .exactRows 0 1 := by
  norm_num [run,lits,prepare,probe,scan,sideBit,Nullivance.Recognition.PatternChecker.read,constRow]
-- Repeated literals are charged. Zero observed atoms require no scalar comparisons.
example : run 1 [] (constRow 0 0) (constRow 1 1) [constRow 0 0] = (.exactRows 0 0,0) := by decide
example : run 1 [0] (constRow 0 0) (constRow 1 1) [] = (.infeasible,4) := by decide
example : (run (1/2) [0] (constRow 0 0) (constRow 1 1)
    [constRow 0 1,constRow 1 0]).1 = .separator .Tpos (.disj (.neg (.atom 0)) (.atom 0)) := by
  norm_num [run,lits,prepare,probe,scan,sideBit,Nullivance.Recognition.PatternChecker.read,constRow,missed,test,literal]
example : (run (1/2) [0] (constRow 0 0) (constRow 1 1)
    [constRow 0 0,constRow 1 0,constRow 0 1]).1 = .separator .Tneg (.conj (.neg (.atom 0)) (.atom 0)) := by
  norm_num [run,lits,prepare,probe,scan,sideBit,Nullivance.Recognition.PatternChecker.read,constRow,missed,test,literal]
example : (run (1/2) [0,0] (constRow 0 0) (constRow 1 1)
    [constRow 0 0,constRow 1 1]).2 = 24 := by
  norm_num [run,lits,prepare,probe,scan,sideBit,Nullivance.Recognition.PatternChecker.read,constRow]
