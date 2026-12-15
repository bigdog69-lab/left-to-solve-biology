import TenTriProof0
import TenTriProof1
import TenTriProof2
import TenTriProof3
import TenTriProof4
import TenTriProof5
import TenTriProof6
import TenTriProof7
import TenTriProof8
import TenTriProof9
import TenTriProof10
import TenTriProof11
import TenTriProof12
import TenTriProof13
import TenTriProof14
import TenTriProof15
import TenTriProof16
import TenTriProof17
import TenTriProof18
import TenTriProof19
import TenTriProof20
import TenTriProof21
import TenTriProof22
import TenTriProof23
import TenTriProof24
import TenTriProof25
import TenTriProof26
import TenTriProof27
import TenTriProof28
import TenTriProof29
import TenTriProof30
import TenTriProof31
import TenTriProof32
import TenTriProof33
import TenTriProof34
import TenTriProof35
import TenTriProof36
import TenTriProof37
import TenTriProof38
import TenTriProof39
import TenTriProof40
import TenTriProof41
import TenTriProof42
import TenTriProof43
import TenTriProof44
import TenTriProof45
import TenTriProof46
import TenTriProof47
import TenTriProof48
import TenTriProof49
namespace TenTriSAT
open Resolution
set_option maxHeartbeats 0
theorem all : Span seeds db 1 18729 :=
  (fuse (fuse (fuse (fuse (fuse TenTriProof0 (fuse TenTriProof1 TenTriProof2)) (fuse TenTriProof3 (fuse TenTriProof4 TenTriProof5))) (fuse (fuse TenTriProof6 (fuse TenTriProof7 TenTriProof8)) (fuse TenTriProof9 (fuse TenTriProof10 TenTriProof11)))) (fuse (fuse (fuse TenTriProof12 (fuse TenTriProof13 TenTriProof14)) (fuse TenTriProof15 (fuse TenTriProof16 TenTriProof17))) (fuse (fuse TenTriProof18 (fuse TenTriProof19 TenTriProof20)) (fuse (fuse TenTriProof21 TenTriProof22) (fuse TenTriProof23 TenTriProof24))))) (fuse (fuse (fuse (fuse TenTriProof25 (fuse TenTriProof26 TenTriProof27)) (fuse TenTriProof28 (fuse TenTriProof29 TenTriProof30))) (fuse (fuse TenTriProof31 (fuse TenTriProof32 TenTriProof33)) (fuse TenTriProof34 (fuse TenTriProof35 TenTriProof36)))) (fuse (fuse (fuse TenTriProof37 (fuse TenTriProof38 TenTriProof39)) (fuse TenTriProof40 (fuse TenTriProof41 TenTriProof42))) (fuse (fuse TenTriProof43 (fuse TenTriProof44 TenTriProof45)) (fuse (fuse TenTriProof46 TenTriProof47) (fuse TenTriProof48 TenTriProof49))))))
theorem unsat (t : Nat → Bool) (h : ∀ i, Yes t (seeds i)) : False :=
  Resolution.contradiction (k := 18728) all (by decide +kernel) (by decide +kernel) t h
end TenTriSAT
