import Nullivance.RecognitionExportLiveness

open Nullivance.Recognition
open ExportLiveness

#print axioms result_eq
#print axioms released_peak
#print axioms pinned_peak
#print axioms fresh_export
#print axioms pinned_not_less

example : tracked 0 [] [] 0 0 0 = (⟨.ok (.verified []),0,0,1⟩,0) := by decide +kernel
example : tracked 0 [1] [] 0 0 0 = (⟨.ok (.verified [1]),0,1,3⟩,2) ∧
    tracked 1 [1] [] 0 0 0 = (⟨.ok (.verified [1]),0,1,3⟩,2) := by decide +kernel
example : tracked 0 [3,2,1] [] 0 0 0 = (⟨.ok (.verified [1,2,3]),0,3,7⟩,4) ∧
    tracked 3 [3,2,1] [] 0 0 0 = (⟨.ok (.verified [1,2,3]),0,3,7⟩,6) := by decide +kernel
example : tracked 0 [3,2,1] [8,9] 4 7 5 =
    (⟨.ok (.verified [1,2,3,8,9]),4,10,12⟩,6) ∧
    tracked 3 [3,2,1] [8,9] 4 7 5 =
    (⟨.ok (.verified [1,2,3,8,9]),4,10,12⟩,8) := by decide +kernel
example : (tracked 5 [3,2,1] [] 0 0 0).2 = 8 := by decide +kernel
example : (tracked 5 [] [8,9] 0 0 0).2 = 7 := by decide +kernel
-- Dropped-prefix peak is not total construction events: six-byte acquisition
-- charges 12 made, whereas its unpinned export phase peaks at 7 abstract nodes.
example : let rev : List UInt8 := [6,5,4,3,2,1]
    (tracked 0 rev [] 7 6 0).2 = 7 ∧
    (tracked 6 rev [] 7 6 0).2 = 12 ∧
    (tracked 0 rev [] 7 6 0).1.made = 12 := by decide +kernel
