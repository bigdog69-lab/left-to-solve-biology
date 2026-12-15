import ElevenTriMask0
import ElevenTriMask1
import ElevenTriMask2
import ElevenTriMask3
import ElevenTriMask4
import ElevenTriMask5
import ElevenTriMask6
import ElevenTriMask7
import ElevenTriMask8
import ElevenTriMask9
namespace ElevenTriSAT
open Resolution
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def db : DB := (fork 6400 (fork 2560 (fork 1280 leaf0 leaf320) (fork 3840 leaf640 (fork 5120 leaf960 leaf1280))) (fork 8960 (fork 7680 leaf1600 leaf1920) (fork 10240 leaf2240 (fork 11520 leaf2560 leaf2880))))
def seeds (i : Nat) := if i < 4177 then db (i+1) else db 1
end
end ElevenTriSAT
