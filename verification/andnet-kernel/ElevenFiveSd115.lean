import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20700 (r : Model) : Yes (asgn r) (seeds 20700) :=
  moveClause r 20700 (sparseMask 0x9712cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6013 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed20702 (r : Model) : Yes (asgn r) (seeds 20702) :=
  moveClause r 20702 (sparseMask 0x30004e2cca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6014 r) rfl
  let h1 := pos h (eq40 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20703 (r : Model) : Yes (asgn r) (seeds 20703) :=
  moveClause r 20703 (sparseMask 0x2cc92ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6015 r) rfl
  let h1 := neg h (eq6014 r) rfl
  h0.1 h1

theorem seed20704 (r : Model) : Yes (asgn r) (seeds 20704) :=
  moveClause r 20704 (sparseMask 0x512ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6015 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.1 h1

theorem seed20705 (r : Model) : Yes (asgn r) (seeds 20705) :=
  moveClause r 20705 (sparseMask 0x332ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6015 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed20706 (r : Model) : Yes (asgn r) (seeds 20706) :=
  moveClause r 20706 (sparseMask 0x92ccd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6016 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed20707 (r : Model) : Yes (asgn r) (seeds 20707) :=
  moveClause r 20707 (sparseMask 0xa001c2cce) (by decide +kernel) fun h =>
  let h0 := pos h (eq6016 r) rfl
  let h1 := pos h (eq15 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20708 (r : Model) : Yes (asgn r) (seeds 20708) :=
  moveClause r 20708 (sparseMask 0x2ccd2ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6017 r) rfl
  let h1 := neg h (eq6016 r) rfl
  h0.1 h1

theorem seed20709 (r : Model) : Yes (asgn r) (seeds 20709) :=
  moveClause r 20709 (sparseMask 0x1f12ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6017 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.1 h1

theorem seed20710 (r : Model) : Yes (asgn r) (seeds 20710) :=
  moveClause r 20710 (sparseMask 0x1df2ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6017 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed20711 (r : Model) : Yes (asgn r) (seeds 20711) :=
  moveClause r 20711 (sparseMask 0x1e001f22cce2cd0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6017 r) rfl
  let h1 := pos h (eq6016 r) rfl
  let h2 := pos h (eq250 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20712 (r : Model) : Yes (asgn r) (seeds 20712) :=
  moveClause r 20712 (sparseMask 0x72007e2cd2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6018 r) rfl
  let h1 := pos h (eq64 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20713 (r : Model) : Yes (asgn r) (seeds 20713) :=
  moveClause r 20713 (sparseMask 0x2cd12cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6019 r) rfl
  let h1 := neg h (eq6018 r) rfl
  h0.1 h1

theorem seed20714 (r : Model) : Yes (asgn r) (seeds 20714) :=
  moveClause r 20714 (sparseMask 0x3052cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6019 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.1 h1

theorem seed20715 (r : Model) : Yes (asgn r) (seeds 20715) :=
  moveClause r 20715 (sparseMask 0x2f32cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6019 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed20716 (r : Model) : Yes (asgn r) (seeds 20716) :=
  moveClause r 20716 (sparseMask 0xb72cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6020 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed20717 (r : Model) : Yes (asgn r) (seeds 20717) :=
  moveClause r 20717 (sparseMask 0xab2cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6020 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed20718 (r : Model) : Yes (asgn r) (seeds 20718) :=
  moveClause r 20718 (sparseMask 0xac00b82cd6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6020 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20719 (r : Model) : Yes (asgn r) (seeds 20719) :=
  moveClause r 20719 (sparseMask 0x2cd52cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6021 r) rfl
  let h1 := neg h (eq6020 r) rfl
  h0.1 h1

theorem seed20720 (r : Model) : Yes (asgn r) (seeds 20720) :=
  moveClause r 20720 (sparseMask 0x4132cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6021 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.1 h1

theorem seed20721 (r : Model) : Yes (asgn r) (seeds 20721) :=
  moveClause r 20721 (sparseMask 0x4012cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6021 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed20722 (r : Model) : Yes (asgn r) (seeds 20722) :=
  moveClause r 20722 (sparseMask 0xe600f22cda) (by decide +kernel) fun h =>
  let h0 := pos h (eq6022 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20723 (r : Model) : Yes (asgn r) (seeds 20723) :=
  moveClause r 20723 (sparseMask 0x2cd92cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6023 r) rfl
  let h1 := neg h (eq6022 r) rfl
  h0.1 h1

theorem seed20724 (r : Model) : Yes (asgn r) (seeds 20724) :=
  moveClause r 20724 (sparseMask 0x51b2cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6023 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.1 h1

theorem seed20725 (r : Model) : Yes (asgn r) (seeds 20725) :=
  moveClause r 20725 (sparseMask 0x5092cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6023 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed20726 (r : Model) : Yes (asgn r) (seeds 20726) :=
  moveClause r 20726 (sparseMask 0x11c01502cde) (by decide +kernel) fun h =>
  let h0 := pos h (eq6024 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20727 (r : Model) : Yes (asgn r) (seeds 20727) :=
  moveClause r 20727 (sparseMask 0x2cdd2cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6025 r) rfl
  let h1 := neg h (eq6024 r) rfl
  h0.1 h1

theorem seed20728 (r : Model) : Yes (asgn r) (seeds 20728) :=
  moveClause r 20728 (sparseMask 0x6f32cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6025 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.1 h1

theorem seed20729 (r : Model) : Yes (asgn r) (seeds 20729) :=
  moveClause r 20729 (sparseMask 0x6e72cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6025 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed20730 (r : Model) : Yes (asgn r) (seeds 20730) :=
  moveClause r 20730 (sparseMask 0x12001762ce2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6026 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20731 (r : Model) : Yes (asgn r) (seeds 20731) :=
  moveClause r 20731 (sparseMask 0x2ce12ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6027 r) rfl
  let h1 := neg h (eq6026 r) rfl
  h0.1 h1

theorem seed20732 (r : Model) : Yes (asgn r) (seeds 20732) :=
  moveClause r 20732 (sparseMask 0x7bb2ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6027 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.1 h1

theorem seed20733 (r : Model) : Yes (asgn r) (seeds 20733) :=
  moveClause r 20733 (sparseMask 0x7b12ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6027 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed20734 (r : Model) : Yes (asgn r) (seeds 20734) :=
  moveClause r 20734 (sparseMask 0x128019a2ce6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6028 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20735 (r : Model) : Yes (asgn r) (seeds 20735) :=
  moveClause r 20735 (sparseMask 0x2ce52ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6029 r) rfl
  let h1 := neg h (eq6028 r) rfl
  h0.1 h1

theorem seed20736 (r : Model) : Yes (asgn r) (seeds 20736) :=
  moveClause r 20736 (sparseMask 0x9092ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6029 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.1 h1

theorem seed20737 (r : Model) : Yes (asgn r) (seeds 20737) :=
  moveClause r 20737 (sparseMask 0x8fd2ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6029 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed20738 (r : Model) : Yes (asgn r) (seeds 20738) :=
  moveClause r 20738 (sparseMask 0x19d2ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6030 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed20739 (r : Model) : Yes (asgn r) (seeds 20739) :=
  moveClause r 20739 (sparseMask 0x12b2ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6030 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.2 h1

theorem seed20740 (r : Model) : Yes (asgn r) (seeds 20740) :=
  moveClause r 20740 (sparseMask 0x12c019e2cea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6030 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20741 (r : Model) : Yes (asgn r) (seeds 20741) :=
  moveClause r 20741 (sparseMask 0x2ce92ceb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6031 r) rfl
  let h1 := neg h (eq6030 r) rfl
  h0.1 h1

theorem seed20742 (r : Model) : Yes (asgn r) (seeds 20742) :=
  moveClause r 20742 (sparseMask 0x97d2ceb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6031 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.1 h1

theorem seed20743 (r : Model) : Yes (asgn r) (seeds 20743) :=
  moveClause r 20743 (sparseMask 0x9712ceb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6031 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed20744 (r : Model) : Yes (asgn r) (seeds 20744) :=
  moveClause r 20744 (sparseMask 0x972097e2cea2cec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6031 r) rfl
  let h1 := pos h (eq6030 r) rfl
  let h2 := pos h (eq1216 r) rfl
  let h3 := pos h (eq1210 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20746 (r : Model) : Yes (asgn r) (seeds 20746) :=
  moveClause r 20746 (sparseMask 0x2f2ced) (by decide +kernel) fun h =>
  let h0 := neg h (eq6032 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed20747 (r : Model) : Yes (asgn r) (seeds 20747) :=
  moveClause r 20747 (sparseMask 0x3000582cee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6032 r) rfl
  let h1 := pos h (eq45 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20748 (r : Model) : Yes (asgn r) (seeds 20748) :=
  moveClause r 20748 (sparseMask 0x2ced2cef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6033 r) rfl
  let h1 := neg h (eq6032 r) rfl
  h0.1 h1

theorem seed20749 (r : Model) : Yes (asgn r) (seeds 20749) :=
  moveClause r 20749 (sparseMask 0x5b2cef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6033 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.1 h1

theorem seed20750 (r : Model) : Yes (asgn r) (seeds 20750) :=
  moveClause r 20750 (sparseMask 0x332cef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6033 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed20751 (r : Model) : Yes (asgn r) (seeds 20751) :=
  moveClause r 20751 (sparseMask 0x34005c2cee2cf0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6033 r) rfl
  let h1 := pos h (eq6032 r) rfl
  let h2 := pos h (eq47 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20752 (r : Model) : Yes (asgn r) (seeds 20752) :=
  moveClause r 20752 (sparseMask 0x92cf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6034 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed20753 (r : Model) : Yes (asgn r) (seeds 20753) :=
  moveClause r 20753 (sparseMask 0xa00222cf2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6034 r) rfl
  let h1 := pos h (eq18 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20754 (r : Model) : Yes (asgn r) (seeds 20754) :=
  moveClause r 20754 (sparseMask 0x2cf12cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6035 r) rfl
  let h1 := neg h (eq6034 r) rfl
  h0.1 h1

theorem seed20755 (r : Model) : Yes (asgn r) (seeds 20755) :=
  moveClause r 20755 (sparseMask 0x1f72cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6035 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.1 h1

theorem seed20756 (r : Model) : Yes (asgn r) (seeds 20756) :=
  moveClause r 20756 (sparseMask 0x1df2cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6035 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed20757 (r : Model) : Yes (asgn r) (seeds 20757) :=
  moveClause r 20757 (sparseMask 0x1e001f82cf22cf4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6035 r) rfl
  let h1 := pos h (eq6034 r) rfl
  let h2 := pos h (eq253 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20758 (r : Model) : Yes (asgn r) (seeds 20758) :=
  moveClause r 20758 (sparseMask 0x7200822cf6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6036 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20759 (r : Model) : Yes (asgn r) (seeds 20759) :=
  moveClause r 20759 (sparseMask 0x2cf52cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6037 r) rfl
  let h1 := neg h (eq6036 r) rfl
  h0.1 h1

theorem seed20760 (r : Model) : Yes (asgn r) (seeds 20760) :=
  moveClause r 20760 (sparseMask 0x30b2cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6037 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.1 h1

theorem seed20761 (r : Model) : Yes (asgn r) (seeds 20761) :=
  moveClause r 20761 (sparseMask 0x2f32cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6037 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed20762 (r : Model) : Yes (asgn r) (seeds 20762) :=
  moveClause r 20762 (sparseMask 0xac00bc2cfa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6038 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20763 (r : Model) : Yes (asgn r) (seeds 20763) :=
  moveClause r 20763 (sparseMask 0x2cf92cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6039 r) rfl
  let h1 := neg h (eq6038 r) rfl
  h0.1 h1

theorem seed20764 (r : Model) : Yes (asgn r) (seeds 20764) :=
  moveClause r 20764 (sparseMask 0x4192cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6039 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.1 h1

theorem seed20765 (r : Model) : Yes (asgn r) (seeds 20765) :=
  moveClause r 20765 (sparseMask 0x4012cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6039 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed20766 (r : Model) : Yes (asgn r) (seeds 20766) :=
  moveClause r 20766 (sparseMask 0xe600f62cfe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6040 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20767 (r : Model) : Yes (asgn r) (seeds 20767) :=
  moveClause r 20767 (sparseMask 0x2cfd2cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6041 r) rfl
  let h1 := neg h (eq6040 r) rfl
  h0.1 h1

theorem seed20768 (r : Model) : Yes (asgn r) (seeds 20768) :=
  moveClause r 20768 (sparseMask 0x5212cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6041 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.1 h1

theorem seed20769 (r : Model) : Yes (asgn r) (seeds 20769) :=
  moveClause r 20769 (sparseMask 0x5092cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6041 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed20770 (r : Model) : Yes (asgn r) (seeds 20770) :=
  moveClause r 20770 (sparseMask 0x1532d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq6042 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed20771 (r : Model) : Yes (asgn r) (seeds 20771) :=
  moveClause r 20771 (sparseMask 0x11c01542d02) (by decide +kernel) fun h =>
  let h0 := pos h (eq6042 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20772 (r : Model) : Yes (asgn r) (seeds 20772) :=
  moveClause r 20772 (sparseMask 0x2d012d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6043 r) rfl
  let h1 := neg h (eq6042 r) rfl
  h0.1 h1

theorem seed20773 (r : Model) : Yes (asgn r) (seeds 20773) :=
  moveClause r 20773 (sparseMask 0x6f92d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6043 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.1 h1

theorem seed20774 (r : Model) : Yes (asgn r) (seeds 20774) :=
  moveClause r 20774 (sparseMask 0x6e72d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6043 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed20775 (r : Model) : Yes (asgn r) (seeds 20775) :=
  moveClause r 20775 (sparseMask 0x6e806fa2d022d04) (by decide +kernel) fun h =>
  let h0 := pos h (eq6043 r) rfl
  let h1 := pos h (eq6042 r) rfl
  let h2 := pos h (eq894 r) rfl
  let h3 := pos h (eq885 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20776 (r : Model) : Yes (asgn r) (seeds 20776) :=
  moveClause r 20776 (sparseMask 0x1792d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq6044 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20777 (r : Model) : Yes (asgn r) (seeds 20777) :=
  moveClause r 20777 (sparseMask 0x11f2d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq6044 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.2 h1

theorem seed20778 (r : Model) : Yes (asgn r) (seeds 20778) :=
  moveClause r 20778 (sparseMask 0x120017a2d06) (by decide +kernel) fun h =>
  let h0 := pos h (eq6044 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20779 (r : Model) : Yes (asgn r) (seeds 20779) :=
  moveClause r 20779 (sparseMask 0x2d052d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6045 r) rfl
  let h1 := neg h (eq6044 r) rfl
  h0.1 h1

theorem seed20780 (r : Model) : Yes (asgn r) (seeds 20780) :=
  moveClause r 20780 (sparseMask 0x7c12d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6045 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.1 h1

theorem seed20781 (r : Model) : Yes (asgn r) (seeds 20781) :=
  moveClause r 20781 (sparseMask 0x7b12d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6045 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed20782 (r : Model) : Yes (asgn r) (seeds 20782) :=
  moveClause r 20782 (sparseMask 0x124019a2d0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6046 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20783 (r : Model) : Yes (asgn r) (seeds 20783) :=
  moveClause r 20783 (sparseMask 0x2d092d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6047 r) rfl
  let h1 := neg h (eq6046 r) rfl
  h0.1 h1

theorem seed20784 (r : Model) : Yes (asgn r) (seeds 20784) :=
  moveClause r 20784 (sparseMask 0x8732d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6047 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.1 h1

theorem seed20785 (r : Model) : Yes (asgn r) (seeds 20785) :=
  moveClause r 20785 (sparseMask 0x8652d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6047 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed20786 (r : Model) : Yes (asgn r) (seeds 20786) :=
  moveClause r 20786 (sparseMask 0x12c01b82d0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6048 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20787 (r : Model) : Yes (asgn r) (seeds 20787) :=
  moveClause r 20787 (sparseMask 0x2d0d2d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6049 r) rfl
  let h1 := neg h (eq6048 r) rfl
  h0.1 h1

theorem seed20788 (r : Model) : Yes (asgn r) (seeds 20788) :=
  moveClause r 20788 (sparseMask 0x9812d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6049 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.1 h1

theorem seed20789 (r : Model) : Yes (asgn r) (seeds 20789) :=
  moveClause r 20789 (sparseMask 0x9712d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6049 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed20791 (r : Model) : Yes (asgn r) (seeds 20791) :=
  moveClause r 20791 (sparseMask 0x2f2d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq6050 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed20792 (r : Model) : Yes (asgn r) (seeds 20792) :=
  moveClause r 20792 (sparseMask 0x3000622d12) (by decide +kernel) fun h =>
  let h0 := pos h (eq6050 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20793 (r : Model) : Yes (asgn r) (seeds 20793) :=
  moveClause r 20793 (sparseMask 0x2d112d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6051 r) rfl
  let h1 := neg h (eq6050 r) rfl
  h0.1 h1

theorem seed20794 (r : Model) : Yes (asgn r) (seeds 20794) :=
  moveClause r 20794 (sparseMask 0x652d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6051 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.1 h1

theorem seed20795 (r : Model) : Yes (asgn r) (seeds 20795) :=
  moveClause r 20795 (sparseMask 0x332d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6051 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed20796 (r : Model) : Yes (asgn r) (seeds 20796) :=
  moveClause r 20796 (sparseMask 0x3400662d122d14) (by decide +kernel) fun h =>
  let h0 := pos h (eq6051 r) rfl
  let h1 := pos h (eq6050 r) rfl
  let h2 := pos h (eq52 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20797 (r : Model) : Yes (asgn r) (seeds 20797) :=
  moveClause r 20797 (sparseMask 0xa00282d16) (by decide +kernel) fun h =>
  let h0 := pos h (eq6052 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20798 (r : Model) : Yes (asgn r) (seeds 20798) :=
  moveClause r 20798 (sparseMask 0x2d152d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6053 r) rfl
  let h1 := neg h (eq6052 r) rfl
  h0.1 h1

theorem seed20799 (r : Model) : Yes (asgn r) (seeds 20799) :=
  moveClause r 20799 (sparseMask 0x1fd2d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6053 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.1 h1

theorem seed20800 (r : Model) : Yes (asgn r) (seeds 20800) :=
  moveClause r 20800 (sparseMask 0x1df2d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6053 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed20801 (r : Model) : Yes (asgn r) (seeds 20801) :=
  moveClause r 20801 (sparseMask 0x7200862d1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6054 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20802 (r : Model) : Yes (asgn r) (seeds 20802) :=
  moveClause r 20802 (sparseMask 0x2d192d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6055 r) rfl
  let h1 := neg h (eq6054 r) rfl
  h0.1 h1

theorem seed20803 (r : Model) : Yes (asgn r) (seeds 20803) :=
  moveClause r 20803 (sparseMask 0x3112d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6055 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.1 h1

theorem seed20804 (r : Model) : Yes (asgn r) (seeds 20804) :=
  moveClause r 20804 (sparseMask 0x2f32d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6055 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed20805 (r : Model) : Yes (asgn r) (seeds 20805) :=
  moveClause r 20805 (sparseMask 0xac00c02d1e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6056 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20806 (r : Model) : Yes (asgn r) (seeds 20806) :=
  moveClause r 20806 (sparseMask 0x2d1d2d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6057 r) rfl
  let h1 := neg h (eq6056 r) rfl
  h0.1 h1

theorem seed20807 (r : Model) : Yes (asgn r) (seeds 20807) :=
  moveClause r 20807 (sparseMask 0x41f2d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6057 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.1 h1

theorem seed20808 (r : Model) : Yes (asgn r) (seeds 20808) :=
  moveClause r 20808 (sparseMask 0x4012d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6057 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed20809 (r : Model) : Yes (asgn r) (seeds 20809) :=
  moveClause r 20809 (sparseMask 0xf92d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq6058 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed20810 (r : Model) : Yes (asgn r) (seeds 20810) :=
  moveClause r 20810 (sparseMask 0xe600fa2d22) (by decide +kernel) fun h =>
  let h0 := pos h (eq6058 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20811 (r : Model) : Yes (asgn r) (seeds 20811) :=
  moveClause r 20811 (sparseMask 0x2d212d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6059 r) rfl
  let h1 := neg h (eq6058 r) rfl
  h0.1 h1

theorem seed20812 (r : Model) : Yes (asgn r) (seeds 20812) :=
  moveClause r 20812 (sparseMask 0x5272d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6059 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.1 h1

theorem seed20813 (r : Model) : Yes (asgn r) (seeds 20813) :=
  moveClause r 20813 (sparseMask 0x5092d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6059 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed20814 (r : Model) : Yes (asgn r) (seeds 20814) :=
  moveClause r 20814 (sparseMask 0x50a05282d222d24) (by decide +kernel) fun h =>
  let h0 := pos h (eq6059 r) rfl
  let h1 := pos h (eq6058 r) rfl
  let h2 := pos h (eq661 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20815 (r : Model) : Yes (asgn r) (seeds 20815) :=
  moveClause r 20815 (sparseMask 0x11c01582d26) (by decide +kernel) fun h =>
  let h0 := pos h (eq6060 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20816 (r : Model) : Yes (asgn r) (seeds 20816) :=
  moveClause r 20816 (sparseMask 0x2d252d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6061 r) rfl
  let h1 := neg h (eq6060 r) rfl
  h0.1 h1

theorem seed20817 (r : Model) : Yes (asgn r) (seeds 20817) :=
  moveClause r 20817 (sparseMask 0x6ff2d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6061 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.1 h1

theorem seed20818 (r : Model) : Yes (asgn r) (seeds 20818) :=
  moveClause r 20818 (sparseMask 0x6e72d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6061 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed20819 (r : Model) : Yes (asgn r) (seeds 20819) :=
  moveClause r 20819 (sparseMask 0x120017e2d2a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6062 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20820 (r : Model) : Yes (asgn r) (seeds 20820) :=
  moveClause r 20820 (sparseMask 0x2d292d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6063 r) rfl
  let h1 := neg h (eq6062 r) rfl
  h0.1 h1

theorem seed20821 (r : Model) : Yes (asgn r) (seeds 20821) :=
  moveClause r 20821 (sparseMask 0x7c72d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6063 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.1 h1

theorem seed20822 (r : Model) : Yes (asgn r) (seeds 20822) :=
  moveClause r 20822 (sparseMask 0x7b12d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6063 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed20823 (r : Model) : Yes (asgn r) (seeds 20823) :=
  moveClause r 20823 (sparseMask 0x124019e2d2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6064 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20824 (r : Model) : Yes (asgn r) (seeds 20824) :=
  moveClause r 20824 (sparseMask 0x2d2d2d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6065 r) rfl
  let h1 := neg h (eq6064 r) rfl
  h0.1 h1

theorem seed20825 (r : Model) : Yes (asgn r) (seeds 20825) :=
  moveClause r 20825 (sparseMask 0x8792d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6065 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.1 h1

theorem seed20826 (r : Model) : Yes (asgn r) (seeds 20826) :=
  moveClause r 20826 (sparseMask 0x8652d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6065 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed20827 (r : Model) : Yes (asgn r) (seeds 20827) :=
  moveClause r 20827 (sparseMask 0x12801b82d32) (by decide +kernel) fun h =>
  let h0 := pos h (eq6066 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20828 (r : Model) : Yes (asgn r) (seeds 20828) :=
  moveClause r 20828 (sparseMask 0x2d312d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6067 r) rfl
  let h1 := neg h (eq6066 r) rfl
  h0.1 h1

theorem seed20829 (r : Model) : Yes (asgn r) (seeds 20829) :=
  moveClause r 20829 (sparseMask 0x90f2d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6067 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.1 h1

theorem seed20830 (r : Model) : Yes (asgn r) (seeds 20830) :=
  moveClause r 20830 (sparseMask 0x8fd2d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6067 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed20832 (r : Model) : Yes (asgn r) (seeds 20832) :=
  moveClause r 20832 (sparseMask 0x432d35) (by decide +kernel) fun h =>
  let h0 := neg h (eq6068 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed20833 (r : Model) : Yes (asgn r) (seeds 20833) :=
  moveClause r 20833 (sparseMask 0x392d35) (by decide +kernel) fun h =>
  let h0 := neg h (eq6068 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed20834 (r : Model) : Yes (asgn r) (seeds 20834) :=
  moveClause r 20834 (sparseMask 0x3a00442d36) (by decide +kernel) fun h =>
  let h0 := pos h (eq6068 r) rfl
  let h1 := pos h (eq35 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20835 (r : Model) : Yes (asgn r) (seeds 20835) :=
  moveClause r 20835 (sparseMask 0x2d352d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6069 r) rfl
  let h1 := neg h (eq6068 r) rfl
  h0.1 h1

theorem seed20836 (r : Model) : Yes (asgn r) (seeds 20836) :=
  moveClause r 20836 (sparseMask 0x472d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6069 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.1 h1

theorem seed20837 (r : Model) : Yes (asgn r) (seeds 20837) :=
  moveClause r 20837 (sparseMask 0x3d2d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6069 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed20838 (r : Model) : Yes (asgn r) (seeds 20838) :=
  moveClause r 20838 (sparseMask 0x3e00482d362d38) (by decide +kernel) fun h =>
  let h0 := pos h (eq6069 r) rfl
  let h1 := pos h (eq6068 r) rfl
  let h2 := pos h (eq37 r) rfl
  let h3 := pos h (eq32 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20839 (r : Model) : Yes (asgn r) (seeds 20839) :=
  moveClause r 20839 (sparseMask 0x152d39) (by decide +kernel) fun h =>
  let h0 := neg h (eq6070 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed20840 (r : Model) : Yes (asgn r) (seeds 20840) :=
  moveClause r 20840 (sparseMask 0xf2d39) (by decide +kernel) fun h =>
  let h0 := neg h (eq6070 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed20841 (r : Model) : Yes (asgn r) (seeds 20841) :=
  moveClause r 20841 (sparseMask 0x1000162d3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6070 r) rfl
  let h1 := pos h (eq12 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20842 (r : Model) : Yes (asgn r) (seeds 20842) :=
  moveClause r 20842 (sparseMask 0x2d392d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6071 r) rfl
  let h1 := neg h (eq6070 r) rfl
  h0.1 h1

theorem seed20843 (r : Model) : Yes (asgn r) (seeds 20843) :=
  moveClause r 20843 (sparseMask 0x1eb2d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6071 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.1 h1

theorem seed20844 (r : Model) : Yes (asgn r) (seeds 20844) :=
  moveClause r 20844 (sparseMask 0x1e52d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6071 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed20845 (r : Model) : Yes (asgn r) (seeds 20845) :=
  moveClause r 20845 (sparseMask 0x1e601ec2d3a2d3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6071 r) rfl
  let h1 := pos h (eq6070 r) rfl
  let h2 := pos h (eq247 r) rfl
  let h3 := pos h (eq244 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20846 (r : Model) : Yes (asgn r) (seeds 20846) :=
  moveClause r 20846 (sparseMask 0x792d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6072 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed20847 (r : Model) : Yes (asgn r) (seeds 20847) :=
  moveClause r 20847 (sparseMask 0x752d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6072 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed20848 (r : Model) : Yes (asgn r) (seeds 20848) :=
  moveClause r 20848 (sparseMask 0x76007a2d3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6072 r) rfl
  let h1 := pos h (eq62 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20849 (r : Model) : Yes (asgn r) (seeds 20849) :=
  moveClause r 20849 (sparseMask 0x2d3d2d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6073 r) rfl
  let h1 := neg h (eq6072 r) rfl
  h0.1 h1

theorem seed20850 (r : Model) : Yes (asgn r) (seeds 20850) :=
  moveClause r 20850 (sparseMask 0x2ff2d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6073 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.1 h1

theorem seed20851 (r : Model) : Yes (asgn r) (seeds 20851) :=
  moveClause r 20851 (sparseMask 0x2f92d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6073 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed20852 (r : Model) : Yes (asgn r) (seeds 20852) :=
  moveClause r 20852 (sparseMask 0x2fa03002d3e2d40) (by decide +kernel) fun h =>
  let h0 := pos h (eq6073 r) rfl
  let h1 := pos h (eq6072 r) rfl
  let h2 := pos h (eq385 r) rfl
  let h3 := pos h (eq382 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20853 (r : Model) : Yes (asgn r) (seeds 20853) :=
  moveClause r 20853 (sparseMask 0xb32d41) (by decide +kernel) fun h =>
  let h0 := neg h (eq6074 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed20854 (r : Model) : Yes (asgn r) (seeds 20854) :=
  moveClause r 20854 (sparseMask 0xaf2d41) (by decide +kernel) fun h =>
  let h0 := neg h (eq6074 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed20855 (r : Model) : Yes (asgn r) (seeds 20855) :=
  moveClause r 20855 (sparseMask 0xb000b42d42) (by decide +kernel) fun h =>
  let h0 := pos h (eq6074 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20856 (r : Model) : Yes (asgn r) (seeds 20856) :=
  moveClause r 20856 (sparseMask 0x2d412d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6075 r) rfl
  let h1 := neg h (eq6074 r) rfl
  h0.1 h1

theorem seed20857 (r : Model) : Yes (asgn r) (seeds 20857) :=
  moveClause r 20857 (sparseMask 0x40d2d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6075 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.1 h1

theorem seed20858 (r : Model) : Yes (asgn r) (seeds 20858) :=
  moveClause r 20858 (sparseMask 0x4072d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6075 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed20859 (r : Model) : Yes (asgn r) (seeds 20859) :=
  moveClause r 20859 (sparseMask 0x408040e2d422d44) (by decide +kernel) fun h =>
  let h0 := pos h (eq6075 r) rfl
  let h1 := pos h (eq6074 r) rfl
  let h2 := pos h (eq520 r) rfl
  let h3 := pos h (eq517 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20860 (r : Model) : Yes (asgn r) (seeds 20860) :=
  moveClause r 20860 (sparseMask 0xed2d45) (by decide +kernel) fun h =>
  let h0 := neg h (eq6076 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed20861 (r : Model) : Yes (asgn r) (seeds 20861) :=
  moveClause r 20861 (sparseMask 0xe92d45) (by decide +kernel) fun h =>
  let h0 := neg h (eq6076 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed20862 (r : Model) : Yes (asgn r) (seeds 20862) :=
  moveClause r 20862 (sparseMask 0xea00ee2d46) (by decide +kernel) fun h =>
  let h0 := pos h (eq6076 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20863 (r : Model) : Yes (asgn r) (seeds 20863) :=
  moveClause r 20863 (sparseMask 0x2d452d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6077 r) rfl
  let h1 := neg h (eq6076 r) rfl
  h0.1 h1

theorem seed20864 (r : Model) : Yes (asgn r) (seeds 20864) :=
  moveClause r 20864 (sparseMask 0x5152d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6077 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.1 h1

theorem seed20865 (r : Model) : Yes (asgn r) (seeds 20865) :=
  moveClause r 20865 (sparseMask 0x50f2d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6077 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed20866 (r : Model) : Yes (asgn r) (seeds 20866) :=
  moveClause r 20866 (sparseMask 0x51005162d462d48) (by decide +kernel) fun h =>
  let h0 := pos h (eq6077 r) rfl
  let h1 := pos h (eq6076 r) rfl
  let h2 := pos h (eq652 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20867 (r : Model) : Yes (asgn r) (seeds 20867) :=
  moveClause r 20867 (sparseMask 0x11f2d49) (by decide +kernel) fun h =>
  let h0 := neg h (eq6078 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed20868 (r : Model) : Yes (asgn r) (seeds 20868) :=
  moveClause r 20868 (sparseMask 0x11b2d49) (by decide +kernel) fun h =>
  let h0 := neg h (eq6078 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.2 h1

theorem seed20869 (r : Model) : Yes (asgn r) (seeds 20869) :=
  moveClause r 20869 (sparseMask 0x11c01202d4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6078 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20870 (r : Model) : Yes (asgn r) (seeds 20870) :=
  moveClause r 20870 (sparseMask 0x2d492d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6079 r) rfl
  let h1 := neg h (eq6078 r) rfl
  h0.1 h1

theorem seed20871 (r : Model) : Yes (asgn r) (seeds 20871) :=
  moveClause r 20871 (sparseMask 0x60f2d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6079 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.1 h1

theorem seed20872 (r : Model) : Yes (asgn r) (seeds 20872) :=
  moveClause r 20872 (sparseMask 0x6092d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6079 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed20873 (r : Model) : Yes (asgn r) (seeds 20873) :=
  moveClause r 20873 (sparseMask 0x60a06102d4a2d4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6079 r) rfl
  let h1 := pos h (eq6078 r) rfl
  let h2 := pos h (eq777 r) rfl
  let h3 := pos h (eq774 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20874 (r : Model) : Yes (asgn r) (seeds 20874) :=
  moveClause r 20874 (sparseMask 0x1752d4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6080 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20875 (r : Model) : Yes (asgn r) (seeds 20875) :=
  moveClause r 20875 (sparseMask 0x14f2d4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6080 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.2 h1

theorem seed20876 (r : Model) : Yes (asgn r) (seeds 20876) :=
  moveClause r 20876 (sparseMask 0x15001762d4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6080 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20877 (r : Model) : Yes (asgn r) (seeds 20877) :=
  moveClause r 20877 (sparseMask 0x2d4d2d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6081 r) rfl
  let h1 := neg h (eq6080 r) rfl
  h0.1 h1

theorem seed20878 (r : Model) : Yes (asgn r) (seeds 20878) :=
  moveClause r 20878 (sparseMask 0x86d2d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6081 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.1 h1

theorem seed20879 (r : Model) : Yes (asgn r) (seeds 20879) :=
  moveClause r 20879 (sparseMask 0x8692d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6081 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

end ElevenFiveSAT
