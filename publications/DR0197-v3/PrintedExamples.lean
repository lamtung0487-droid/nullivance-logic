import Nullivance
open Nullivance.Recognition.JointMeasurements
#guard run #[2,1,50,10,0,40,0,70,100,80,100] ==
  (.feasible [(40,70),(0,100)],38)
#guard run #[2,1,50,10,0,60,0,35,100,80,100] ==
  (.conflict (Clash.mk 0 0 1 0 5 7 60 35),42)
open Nullivance.Recognition.ArchiveHistory
example : compareRows [#[40,0,60,100],#[30,0,80,100]]
    [#[40,0,60,100],#[35,0,80,100]] =
  (some (1,.byte (ByteGap.mk 0 (some 30) (some 35))),8) := by decide
