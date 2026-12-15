import ElevenFiveSeedMask0
import ElevenFiveSeedMask1
import ElevenFiveSeedMask2
import ElevenFiveSeedMask3
import ElevenFiveSeedMask4
import ElevenFiveSeedMask5
import ElevenFiveSeedMask6
import ElevenFiveSeedMask7
import ElevenFiveSeedMask8
import ElevenFiveSeedMask9
import ElevenFiveSeedMask10
import ElevenFiveSeedMask11
import ElevenFiveSeedMask12
import ElevenFiveSeedMask13
import ElevenFiveSeedMask14
import ElevenFiveSeedMask15
import ElevenFiveSeedMask16
import ElevenFiveSeedMask17
import ElevenFiveSeedMask18
import ElevenFiveSeedMask19
import ElevenFiveSeedMask20
namespace ElevenFiveSAT
open Resolution
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def sdb : DB := (ResolutionFast.select 15000 (ResolutionFast.select 7500 (ResolutionFast.select 3000 (ResolutionFast.select 1500 sp0 sp1500) (ResolutionFast.select 4500 sp3000 (ResolutionFast.select 6000 sp4500 sp6000))) (ResolutionFast.select 10500 (ResolutionFast.select 9000 sp7500 sp9000) (ResolutionFast.select 12000 sp10500 (ResolutionFast.select 13500 sp12000 sp13500)))) (ResolutionFast.select 22500 (ResolutionFast.select 18000 (ResolutionFast.select 16500 sp15000 sp16500) (ResolutionFast.select 19500 sp18000 (ResolutionFast.select 21000 sp19500 sp21000))) (ResolutionFast.select 27000 (ResolutionFast.select 24000 sp22500 (ResolutionFast.select 25500 sp24000 sp25500)) (ResolutionFast.select 28500 sp27000 (ResolutionFast.select 30000 sp28500 sp30000)))))
def seeds (i : Nat) : Nat := if i < 30202 then sdb i else sdb 0
end
end ElevenFiveSAT
