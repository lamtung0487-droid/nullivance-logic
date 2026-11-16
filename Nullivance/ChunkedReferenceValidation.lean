import Nullivance.RecognitionChunkedReference

open Nullivance.Recognition
open Nullivance.Recognition.ChunkedReference

#print axioms feed_append
#print axioms feed_nil
#print axioms batch_equiv
#print axioms matched_iff
#print axioms invalid_iff
#print axioms chunks_flatten
#print axioms chunks_matched_iff
#print axioms invalid_absorbing
#print axioms premature_finish

example : finish (feedChunks (initial 0 []) [[],[],[]]) = .matched := by decide +kernel
example : finish (feedChunks (initial 0 [true,false])
    [[expectedContactRow 0 true],[],[expectedContactRow 1 false]]) = .matched := by
  decide +kernel
example : finish (feedChunks (initial 0 [false,false])
    [[expectedContactRow 0 true],[([],[],[])]]) = .invalid := by decide +kernel
example : finish (feedChunks (initial 0 [true,false])
    [[expectedContactRow 0 true]]) = .mismatch := by decide +kernel
example : finish (feedChunks (initial 0 [true])
    [[expectedContactRow 0 true],[expectedContactRow 1 true]]) = .mismatch := by
  decide +kernel
example :
    let s := feed (initial 0 [false,true]) [expectedContactRow 0 true]
    s.equal = false ∧ (feed s [expectedContactRow 1 true]).equal = false ∧
    finish (feed s [expectedContactRow 1 true]) = .mismatch := by decide +kernel
example : finish (feedChunks (initial 6 [false,true])
    [[expectedContactRow 6 false],[expectedContactRow 7 true]]) = .matched := by
  decide +kernel
