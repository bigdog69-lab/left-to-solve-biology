import ElevenQuadMask0
import ElevenQuadMask1
import ElevenQuadMask2
import ElevenQuadMask3
import ElevenQuadMask4
import ElevenQuadMask5
import ElevenQuadMask6
import ElevenQuadMask7
import ElevenQuadMask8
import ElevenQuadMask9
import ElevenQuadMask10
import ElevenQuadMask11
import ElevenQuadMask12
import ElevenQuadMask13
import ElevenQuadMask14
import ElevenQuadMask15
import ElevenQuadMask16
import ElevenQuadMask17
import ElevenQuadMask18
import ElevenQuadMask19
import ElevenQuadMask20
import ElevenQuadMask21
import ElevenQuadMask22
import ElevenQuadMask23
import ElevenQuadMask24
import ElevenQuadMask25
import ElevenQuadMask26
import ElevenQuadMask27
import ElevenQuadMask28
import ElevenQuadMask29
import ElevenQuadMask30
import ElevenQuadMask31
import ElevenQuadMask32
import ElevenQuadMask33
import ElevenQuadMask34
import ElevenQuadMask35
import ElevenQuadMask36
import ElevenQuadMask37
import ElevenQuadMask38
import ElevenQuadMask39
import ElevenQuadMask40
import ElevenQuadMask41
import ElevenQuadMask42
import ElevenQuadMask43
import ElevenQuadMask44
import ElevenQuadMask45
import ElevenQuadMask46
namespace ElevenQuadSAT
open Resolution
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section
def db : DB := (ResolutionFast.select 64400 (ResolutionFast.select 30800 (ResolutionFast.select 14000 (ResolutionFast.select 5600 (ResolutionFast.select 2800 part0 part2800) (ResolutionFast.select 8400 part5600 (ResolutionFast.select 11200 part8400 part11200))) (ResolutionFast.select 22400 (ResolutionFast.select 16800 part14000 (ResolutionFast.select 19600 part16800 part19600)) (ResolutionFast.select 25200 part22400 (ResolutionFast.select 28000 part25200 part28000)))) (ResolutionFast.select 47600 (ResolutionFast.select 39200 (ResolutionFast.select 33600 part30800 (ResolutionFast.select 36400 part33600 part36400)) (ResolutionFast.select 42000 part39200 (ResolutionFast.select 44800 part42000 part44800))) (ResolutionFast.select 56000 (ResolutionFast.select 50400 part47600 (ResolutionFast.select 53200 part50400 part53200)) (ResolutionFast.select 58800 part56000 (ResolutionFast.select 61600 part58800 part61600))))) (ResolutionFast.select 98000 (ResolutionFast.select 81200 (ResolutionFast.select 72800 (ResolutionFast.select 67200 part64400 (ResolutionFast.select 70000 part67200 part70000)) (ResolutionFast.select 75600 part72800 (ResolutionFast.select 78400 part75600 part78400))) (ResolutionFast.select 89600 (ResolutionFast.select 84000 part81200 (ResolutionFast.select 86800 part84000 part86800)) (ResolutionFast.select 92400 part89600 (ResolutionFast.select 95200 part92400 part95200)))) (ResolutionFast.select 114800 (ResolutionFast.select 106400 (ResolutionFast.select 100800 part98000 (ResolutionFast.select 103600 part100800 part103600)) (ResolutionFast.select 109200 part106400 (ResolutionFast.select 112000 part109200 part112000))) (ResolutionFast.select 123200 (ResolutionFast.select 117600 part114800 (ResolutionFast.select 120400 part117600 part120400)) (ResolutionFast.select 126000 part123200 (ResolutionFast.select 128800 part126000 part128800))))))
def seeds (i : Nat) := if i < 13640 then db (i+1) else db 1
end
end ElevenQuadSAT
