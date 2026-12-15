import NineProof0
import NineProof1
import NineProof2
import NineProof3
import NineProof4
import NineProof5
import NineProof6
import NineProof7
import NineProof8
import NineProof9
import NineProof10
namespace NineSAT
open Resolution
set_option maxHeartbeats 0
theorem all : Span seeds db 1 6297 :=
  (fuse (fuse (fuse NineProof0 NineProof1) (fuse NineProof2 (fuse NineProof3 NineProof4))) (fuse (fuse NineProof5 (fuse NineProof6 NineProof7)) (fuse NineProof8 (fuse NineProof9 NineProof10))))
theorem unsat (t : Nat → Bool) (h : ∀ i, Yes t (seeds i)) : False :=
  Resolution.contradiction (k := 6296) all (by decide +kernel) (by decide +kernel) t h
end NineSAT
