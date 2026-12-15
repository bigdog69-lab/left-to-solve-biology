import ElevenTriProof0
import ElevenTriProof1
import ElevenTriProof2
import ElevenTriProof3
import ElevenTriProof4
import ElevenTriProof5
import ElevenTriProof6
import ElevenTriProof7
import ElevenTriProof8
import ElevenTriProof9
import ElevenTriProof10
import ElevenTriProof11
import ElevenTriProof12
import ElevenTriProof13
import ElevenTriProof14
import ElevenTriProof15
import ElevenTriProof16
import ElevenTriProof17
import ElevenTriProof18
import ElevenTriProof19
import ElevenTriProof20
import ElevenTriProof21
import ElevenTriProof22
import ElevenTriProof23
import ElevenTriProof24
import ElevenTriProof25
import ElevenTriProof26
import ElevenTriProof27
import ElevenTriProof28
import ElevenTriProof29
import ElevenTriProof30
import ElevenTriProof31
import ElevenTriProof32
import ElevenTriProof33
namespace ElevenTriSAT
open Resolution
set_option maxHeartbeats 0
theorem all : Span seeds db 1 11871 :=
  (fuse (fuse (fuse (fuse (fuse ElevenTriProof0 ElevenTriProof1) (fuse ElevenTriProof2 ElevenTriProof3)) (fuse (fuse ElevenTriProof4 ElevenTriProof5) (fuse ElevenTriProof6 ElevenTriProof7))) (fuse (fuse (fuse ElevenTriProof8 ElevenTriProof9) (fuse ElevenTriProof10 ElevenTriProof11)) (fuse (fuse ElevenTriProof12 ElevenTriProof13) (fuse ElevenTriProof14 (fuse ElevenTriProof15 ElevenTriProof16))))) (fuse (fuse (fuse (fuse ElevenTriProof17 ElevenTriProof18) (fuse ElevenTriProof19 ElevenTriProof20)) (fuse (fuse ElevenTriProof21 ElevenTriProof22) (fuse ElevenTriProof23 ElevenTriProof24))) (fuse (fuse (fuse ElevenTriProof25 ElevenTriProof26) (fuse ElevenTriProof27 ElevenTriProof28)) (fuse (fuse ElevenTriProof29 ElevenTriProof30) (fuse ElevenTriProof31 (fuse ElevenTriProof32 ElevenTriProof33))))))
theorem unsat (t : Nat → Bool) (h : ∀ i, Yes t (seeds i)) : False :=
  Resolution.contradiction (k := 11870) all (by decide +kernel) (by decide +kernel) t h
end ElevenTriSAT
