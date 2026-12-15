import TenTriMask0
import TenTriMask1
import TenTriMask2
import TenTriMask3
import TenTriMask4
import TenTriMask5
import TenTriMask6
import TenTriMask7
import TenTriMask8
import TenTriMask9
import TenTriMask10
import TenTriMask11
namespace TenTriSAT
open Resolution
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def db : DB := (fork 9408 (fork 4704 (fork 1568 leaf0 (fork 3136 leaf392 leaf784)) (fork 6272 leaf1176 (fork 7840 leaf1568 leaf1960))) (fork 14112 (fork 10976 leaf2352 (fork 12544 leaf2744 leaf3136)) (fork 15680 leaf3528 (fork 17248 leaf3920 leaf4312))))
def seeds (i : Nat) := if i < 5661 then db (i+1) else db 1
end
end TenTriSAT
