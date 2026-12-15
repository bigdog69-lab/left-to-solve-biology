import HHRun192K0N0
import HHRun192K0N1
import HHRun192K0N2
import HHRun192K0N3
import HHRun192K0N4
import HHRun192K0N5
import HHRun192K0N6
import HHRun192K0N7
import HHRun192K0N8
import HHRun192K0N9
import HHRun192K0N10
import HHRun192K0N11
import HHRun192K0N12
import HHRun192K0N13
import HHRun128K0N0
import HHRun128K0N1
import HHRun128K0N2
import HHRun128K0N3
import HHRun128K0N4
import HHRun128K0N5
import HHRun128K0N6
open HHBatch HHJoint
theorem HHRun.node0 : Node 0 := by
  constructor
  · intro n hn
    have e : (pairRows 0 false).length = 14 := by decide +kernel
    rw [e] at hn
    interval_cases n
    · exact HHRun192K0N0.verified
    · exact HHRun192K0N1.verified
    · exact HHRun192K0N2.verified
    · exact HHRun192K0N3.verified
    · exact HHRun192K0N4.verified
    · exact HHRun192K0N5.verified
    · exact HHRun192K0N6.verified
    · exact HHRun192K0N7.verified
    · exact HHRun192K0N8.verified
    · exact HHRun192K0N9.verified
    · exact HHRun192K0N10.verified
    · exact HHRun192K0N11.verified
    · exact HHRun192K0N12.verified
    · exact HHRun192K0N13.verified
  · intro n hn
    have e : (quadRows 0 1 (false,false)).length = 7 := by decide +kernel
    rw [e] at hn
    interval_cases n
    · exact HHRun128K0N0.verified
    · exact HHRun128K0N1.verified
    · exact HHRun128K0N2.verified
    · exact HHRun128K0N3.verified
    · exact HHRun128K0N4.verified
    · exact HHRun128K0N5.verified
    · exact HHRun128K0N6.verified
