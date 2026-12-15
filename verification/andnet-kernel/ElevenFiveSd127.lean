import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22860 (r : Model) : Yes (asgn r) (seeds 22860) :=
  moveClause r 22860 (sparseMask 0x83a083c33ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6945 r) rfl
  let h1 := pos h (eq1055 r) rfl
  let h2 := pos h (eq1054 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22861 (r : Model) : Yes (asgn r) (seeds 22861) :=
  moveClause r 22861 (sparseMask 0x77e078033ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6946 r) rfl
  let h1 := pos h (eq961 r) rfl
  let h2 := pos h (eq960 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22863 (r : Model) : Yes (asgn r) (seeds 22863) :=
  moveClause r 22863 (sparseMask 0x8680870087c33f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6947 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1081 r) rfl
  let h3 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22864 (r : Model) : Yes (asgn r) (seeds 22864) :=
  moveClause r 22864 (sparseMask 0x95c096033f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6948 r) rfl
  let h1 := pos h (eq1201 r) rfl
  let h2 := pos h (eq1199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22865 (r : Model) : Yes (asgn r) (seeds 22865) :=
  moveClause r 22865 (sparseMask 0x8680870087633f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6949 r) rfl
  let h1 := pos h (eq1084 r) rfl
  let h2 := pos h (eq1081 r) rfl
  let h3 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22866 (r : Model) : Yes (asgn r) (seeds 22866) :=
  moveClause r 22866 (sparseMask 0x9c209c633f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6950 r) rfl
  let h1 := pos h (eq1252 r) rfl
  let h2 := pos h (eq1250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22868 (r : Model) : Yes (asgn r) (seeds 22868) :=
  moveClause r 22868 (sparseMask 0x900090c091233f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6951 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22869 (r : Model) : Yes (asgn r) (seeds 22869) :=
  moveClause r 22869 (sparseMask 0x838083c33fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6952 r) rfl
  let h1 := pos h (eq1055 r) rfl
  let h2 := pos h (eq1053 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22870 (r : Model) : Yes (asgn r) (seeds 22870) :=
  moveClause r 22870 (sparseMask 0x77c078033fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6953 r) rfl
  let h1 := pos h (eq961 r) rfl
  let h2 := pos h (eq959 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22871 (r : Model) : Yes (asgn r) (seeds 22871) :=
  moveClause r 22871 (sparseMask 0x9000908091233fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6954 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1157 r) rfl
  let h3 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22872 (r : Model) : Yes (asgn r) (seeds 22872) :=
  moveClause r 22872 (sparseMask 0x8de08e23400) (by decide +kernel) fun h =>
  let h0 := pos h (eq6955 r) rfl
  let h1 := pos h (eq1138 r) rfl
  let h2 := pos h (eq1136 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22874 (r : Model) : Yes (asgn r) (seeds 22874) :=
  moveClause r 22874 (sparseMask 0x9000908090c3402) (by decide +kernel) fun h =>
  let h0 := pos h (eq6956 r) rfl
  let h1 := pos h (eq1159 r) rfl
  let h2 := pos h (eq1157 r) rfl
  let h3 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22875 (r : Model) : Yes (asgn r) (seeds 22875) :=
  moveClause r 22875 (sparseMask 0x9c209c43404) (by decide +kernel) fun h =>
  let h0 := pos h (eq6957 r) rfl
  let h1 := pos h (eq1251 r) rfl
  let h2 := pos h (eq1250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22876 (r : Model) : Yes (asgn r) (seeds 22876) :=
  moveClause r 22876 (sparseMask 0x974098009843406) (by decide +kernel) fun h =>
  let h0 := pos h (eq6958 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22877 (r : Model) : Yes (asgn r) (seeds 22877) :=
  moveClause r 22877 (sparseMask 0x838083a3408) (by decide +kernel) fun h =>
  let h0 := pos h (eq6959 r) rfl
  let h1 := pos h (eq1054 r) rfl
  let h2 := pos h (eq1053 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22878 (r : Model) : Yes (asgn r) (seeds 22878) :=
  moveClause r 22878 (sparseMask 0x77c077e340a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6960 r) rfl
  let h1 := pos h (eq960 r) rfl
  let h2 := pos h (eq959 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22880 (r : Model) : Yes (asgn r) (seeds 22880) :=
  moveClause r 22880 (sparseMask 0x974097c0984340c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6961 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1215 r) rfl
  let h3 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22881 (r : Model) : Yes (asgn r) (seeds 22881) :=
  moveClause r 22881 (sparseMask 0x8de08e0340e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6962 r) rfl
  let h1 := pos h (eq1137 r) rfl
  let h2 := pos h (eq1136 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22883 (r : Model) : Yes (asgn r) (seeds 22883) :=
  moveClause r 22883 (sparseMask 0x974097c09803410) (by decide +kernel) fun h =>
  let h0 := pos h (eq6963 r) rfl
  let h1 := pos h (eq1217 r) rfl
  let h2 := pos h (eq1215 r) rfl
  let h3 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22884 (r : Model) : Yes (asgn r) (seeds 22884) :=
  moveClause r 22884 (sparseMask 0x95c095e3412) (by decide +kernel) fun h =>
  let h0 := pos h (eq6964 r) rfl
  let h1 := pos h (eq1200 r) rfl
  let h2 := pos h (eq1199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22886 (r : Model) : Yes (asgn r) (seeds 22886) :=
  moveClause r 22886 (sparseMask 0x2f602fc030e03143414) (by decide +kernel) fun h =>
  let h0 := pos h (eq6965 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq383 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22887 (r : Model) : Yes (asgn r) (seeds 22887) :=
  moveClause r 22887 (sparseMask 0x8e0092009e00a23416) (by decide +kernel) fun h =>
  let h0 := pos h (eq6966 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq74 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22888 (r : Model) : Yes (asgn r) (seeds 22888) :=
  moveClause r 22888 (sparseMask 0x2f602fc030803143418) (by decide +kernel) fun h =>
  let h0 := pos h (eq6967 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq383 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22889 (r : Model) : Yes (asgn r) (seeds 22889) :=
  moveClause r 22889 (sparseMask 0x8e0092009a00a2341a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6968 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq74 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22890 (r : Model) : Yes (asgn r) (seeds 22890) :=
  moveClause r 22890 (sparseMask 0x2f602fc0308030e341c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6969 r) rfl
  let h1 := pos h (eq392 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq383 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22891 (r : Model) : Yes (asgn r) (seeds 22891) :=
  moveClause r 22891 (sparseMask 0x8e0092009a009e341e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6970 r) rfl
  let h1 := pos h (eq80 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq74 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22892 (r : Model) : Yes (asgn r) (seeds 22892) :=
  moveClause r 22892 (sparseMask 0x404040a041c04223420) (by decide +kernel) fun h =>
  let h0 := pos h (eq6971 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq518 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22893 (r : Model) : Yes (asgn r) (seeds 22893) :=
  moveClause r 22893 (sparseMask 0xc800cc00d800dc3422) (by decide +kernel) fun h =>
  let h0 := pos h (eq6972 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq103 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22894 (r : Model) : Yes (asgn r) (seeds 22894) :=
  moveClause r 22894 (sparseMask 0x404040a041604223424) (by decide +kernel) fun h =>
  let h0 := pos h (eq6973 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq518 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22895 (r : Model) : Yes (asgn r) (seeds 22895) :=
  moveClause r 22895 (sparseMask 0xc800cc00d400dc3426) (by decide +kernel) fun h =>
  let h0 := pos h (eq6974 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq103 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22896 (r : Model) : Yes (asgn r) (seeds 22896) :=
  moveClause r 22896 (sparseMask 0x404040a0416041c3428) (by decide +kernel) fun h =>
  let h0 := pos h (eq6975 r) rfl
  let h1 := pos h (eq527 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq518 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22897 (r : Model) : Yes (asgn r) (seeds 22897) :=
  moveClause r 22897 (sparseMask 0xc800cc00d400d8342a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6976 r) rfl
  let h1 := pos h (eq109 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq103 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22901 (r : Model) : Yes (asgn r) (seeds 22901) :=
  moveClause r 22901 (sparseMask 0x50c05120524052a342c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6977 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq650 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22902 (r : Model) : Yes (asgn r) (seeds 22902) :=
  moveClause r 22902 (sparseMask 0x102010601120116342e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6978 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq132 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22904 (r : Model) : Yes (asgn r) (seeds 22904) :=
  moveClause r 22904 (sparseMask 0x50c0512051e052a3430) (by decide +kernel) fun h =>
  let h0 := pos h (eq6979 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq650 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22905 (r : Model) : Yes (asgn r) (seeds 22905) :=
  moveClause r 22905 (sparseMask 0x1020106010e01163432) (by decide +kernel) fun h =>
  let h0 := pos h (eq6980 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq132 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22907 (r : Model) : Yes (asgn r) (seeds 22907) :=
  moveClause r 22907 (sparseMask 0x50c0512051e05243434) (by decide +kernel) fun h =>
  let h0 := pos h (eq6981 r) rfl
  let h1 := pos h (eq659 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq650 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22908 (r : Model) : Yes (asgn r) (seeds 22908) :=
  moveClause r 22908 (sparseMask 0x1020106010e01123436) (by decide +kernel) fun h =>
  let h0 := pos h (eq6982 r) rfl
  let h1 := pos h (eq138 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq132 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22913 (r : Model) : Yes (asgn r) (seeds 22913) :=
  moveClause r 22913 (sparseMask 0x6233437) (by decide +kernel) fun h =>
  let h0 := neg h (eq6983 r) rfl
  let h1 := neg h (eq787 r) rfl
  h0.1 h1

theorem seed22914 (r : Model) : Yes (asgn r) (seeds 22914) :=
  moveClause r 22914 (sparseMask 0x61d3437) (by decide +kernel) fun h =>
  let h0 := neg h (eq6983 r) rfl
  let h1 := neg h (eq784 r) rfl
  h0.2.1 h1

theorem seed22915 (r : Model) : Yes (asgn r) (seeds 22915) :=
  moveClause r 22915 (sparseMask 0x60c061e06243438) (by decide +kernel) fun h =>
  let h0 := pos h (eq6983 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22916 (r : Model) : Yes (asgn r) (seeds 22916) :=
  moveClause r 22916 (sparseMask 0x13401400144343a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6984 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22918 (r : Model) : Yes (asgn r) (seeds 22918) :=
  moveClause r 22918 (sparseMask 0x60c06180624343c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6985 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq781 r) rfl
  let h3 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22919 (r : Model) : Yes (asgn r) (seeds 22919) :=
  moveClause r 22919 (sparseMask 0x134013c0144343e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6986 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq159 r) rfl
  let h3 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22921 (r : Model) : Yes (asgn r) (seeds 22921) :=
  moveClause r 22921 (sparseMask 0x60c0618061e3440) (by decide +kernel) fun h =>
  let h0 := pos h (eq6987 r) rfl
  let h1 := pos h (eq784 r) rfl
  let h2 := pos h (eq781 r) rfl
  let h3 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22922 (r : Model) : Yes (asgn r) (seeds 22922) :=
  moveClause r 22922 (sparseMask 0x134013c01403442) (by decide +kernel) fun h =>
  let h0 := pos h (eq6988 r) rfl
  let h1 := pos h (eq161 r) rfl
  let h2 := pos h (eq159 r) rfl
  let h3 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22926 (r : Model) : Yes (asgn r) (seeds 22926) :=
  moveClause r 22926 (sparseMask 0x6ea06fc07023444) (by decide +kernel) fun h =>
  let h0 := pos h (eq6989 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22927 (r : Model) : Yes (asgn r) (seeds 22927) :=
  moveClause r 22927 (sparseMask 0x168016c3446) (by decide +kernel) fun h =>
  let h0 := pos h (eq6990 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq181 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22929 (r : Model) : Yes (asgn r) (seeds 22929) :=
  moveClause r 22929 (sparseMask 0x6ea06f607023448) (by decide +kernel) fun h =>
  let h0 := pos h (eq6991 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq892 r) rfl
  let h3 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22930 (r : Model) : Yes (asgn r) (seeds 22930) :=
  moveClause r 22930 (sparseMask 0x164016c344a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6992 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq179 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22931 (r : Model) : Yes (asgn r) (seeds 22931) :=
  moveClause r 22931 (sparseMask 0x6ea06f606fc344c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6993 r) rfl
  let h1 := pos h (eq895 r) rfl
  let h2 := pos h (eq892 r) rfl
  let h3 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22932 (r : Model) : Yes (asgn r) (seeds 22932) :=
  moveClause r 22932 (sparseMask 0x1640168344e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6994 r) rfl
  let h1 := pos h (eq181 r) rfl
  let h2 := pos h (eq179 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22938 (r : Model) : Yes (asgn r) (seeds 22938) :=
  moveClause r 22938 (sparseMask 0x868086c087c3450) (by decide +kernel) fun h =>
  let h0 := pos h (eq6995 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1079 r) rfl
  let h3 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22939 (r : Model) : Yes (asgn r) (seeds 22939) :=
  moveClause r 22939 (sparseMask 0x868086c08763452) (by decide +kernel) fun h =>
  let h0 := pos h (eq6996 r) rfl
  let h1 := pos h (eq1084 r) rfl
  let h2 := pos h (eq1079 r) rfl
  let h3 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22943 (r : Model) : Yes (asgn r) (seeds 22943) :=
  moveClause r 22943 (sparseMask 0x900090409123454) (by decide +kernel) fun h =>
  let h0 := pos h (eq6997 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1155 r) rfl
  let h3 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22945 (r : Model) : Yes (asgn r) (seeds 22945) :=
  moveClause r 22945 (sparseMask 0x9000904090c3456) (by decide +kernel) fun h =>
  let h0 := pos h (eq6998 r) rfl
  let h1 := pos h (eq1159 r) rfl
  let h2 := pos h (eq1155 r) rfl
  let h3 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22948 (r : Model) : Yes (asgn r) (seeds 22948) :=
  moveClause r 22948 (sparseMask 0x974097809843458) (by decide +kernel) fun h =>
  let h0 := pos h (eq6999 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1213 r) rfl
  let h3 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22950 (r : Model) : Yes (asgn r) (seeds 22950) :=
  moveClause r 22950 (sparseMask 0x97409780980345a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7000 r) rfl
  let h1 := pos h (eq1217 r) rfl
  let h2 := pos h (eq1213 r) rfl
  let h3 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22952 (r : Model) : Yes (asgn r) (seeds 22952) :=
  moveClause r 22952 (sparseMask 0x2f602fc03020314345c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7001 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq386 r) rfl
  let h3 := pos h (eq383 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22953 (r : Model) : Yes (asgn r) (seeds 22953) :=
  moveClause r 22953 (sparseMask 0x8e0092009600a2345e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7002 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq76 r) rfl
  let h3 := pos h (eq74 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22954 (r : Model) : Yes (asgn r) (seeds 22954) :=
  moveClause r 22954 (sparseMask 0x2f602fc0302030e3460) (by decide +kernel) fun h =>
  let h0 := pos h (eq7003 r) rfl
  let h1 := pos h (eq392 r) rfl
  let h2 := pos h (eq386 r) rfl
  let h3 := pos h (eq383 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22955 (r : Model) : Yes (asgn r) (seeds 22955) :=
  moveClause r 22955 (sparseMask 0x8e00920096009e3462) (by decide +kernel) fun h =>
  let h0 := pos h (eq7004 r) rfl
  let h1 := pos h (eq80 r) rfl
  let h2 := pos h (eq76 r) rfl
  let h3 := pos h (eq74 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22956 (r : Model) : Yes (asgn r) (seeds 22956) :=
  moveClause r 22956 (sparseMask 0x404040a041004223464) (by decide +kernel) fun h =>
  let h0 := pos h (eq7005 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq521 r) rfl
  let h3 := pos h (eq518 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22957 (r : Model) : Yes (asgn r) (seeds 22957) :=
  moveClause r 22957 (sparseMask 0xc800cc00d000dc3466) (by decide +kernel) fun h =>
  let h0 := pos h (eq7006 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq105 r) rfl
  let h3 := pos h (eq103 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22958 (r : Model) : Yes (asgn r) (seeds 22958) :=
  moveClause r 22958 (sparseMask 0x404040a0410041c3468) (by decide +kernel) fun h =>
  let h0 := pos h (eq7007 r) rfl
  let h1 := pos h (eq527 r) rfl
  let h2 := pos h (eq521 r) rfl
  let h3 := pos h (eq518 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22959 (r : Model) : Yes (asgn r) (seeds 22959) :=
  moveClause r 22959 (sparseMask 0xc800cc00d000d8346a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7008 r) rfl
  let h1 := pos h (eq109 r) rfl
  let h2 := pos h (eq105 r) rfl
  let h3 := pos h (eq103 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22962 (r : Model) : Yes (asgn r) (seeds 22962) :=
  moveClause r 22962 (sparseMask 0x50c05120518052a346c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7009 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq653 r) rfl
  let h3 := pos h (eq650 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22963 (r : Model) : Yes (asgn r) (seeds 22963) :=
  moveClause r 22963 (sparseMask 0x1020106010a0116346e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7010 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq134 r) rfl
  let h3 := pos h (eq132 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22965 (r : Model) : Yes (asgn r) (seeds 22965) :=
  moveClause r 22965 (sparseMask 0x50c0512051805243470) (by decide +kernel) fun h =>
  let h0 := pos h (eq7011 r) rfl
  let h1 := pos h (eq659 r) rfl
  let h2 := pos h (eq653 r) rfl
  let h3 := pos h (eq650 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22966 (r : Model) : Yes (asgn r) (seeds 22966) :=
  moveClause r 22966 (sparseMask 0x1020106010a01123472) (by decide +kernel) fun h =>
  let h0 := pos h (eq7012 r) rfl
  let h1 := pos h (eq138 r) rfl
  let h2 := pos h (eq134 r) rfl
  let h3 := pos h (eq132 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22970 (r : Model) : Yes (asgn r) (seeds 22970) :=
  moveClause r 22970 (sparseMask 0x60c061206243474) (by decide +kernel) fun h =>
  let h0 := pos h (eq7013 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq778 r) rfl
  let h3 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22971 (r : Model) : Yes (asgn r) (seeds 22971) :=
  moveClause r 22971 (sparseMask 0x134013801443476) (by decide +kernel) fun h =>
  let h0 := pos h (eq7014 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq157 r) rfl
  let h3 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22972 (r : Model) : Yes (asgn r) (seeds 22972) :=
  moveClause r 22972 (sparseMask 0x60c0612061e3478) (by decide +kernel) fun h =>
  let h0 := pos h (eq7015 r) rfl
  let h1 := pos h (eq784 r) rfl
  let h2 := pos h (eq778 r) rfl
  let h3 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22973 (r : Model) : Yes (asgn r) (seeds 22973) :=
  moveClause r 22973 (sparseMask 0x13401380140347a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7016 r) rfl
  let h1 := pos h (eq161 r) rfl
  let h2 := pos h (eq157 r) rfl
  let h3 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22978 (r : Model) : Yes (asgn r) (seeds 22978) :=
  moveClause r 22978 (sparseMask 0x6ea06f00702347c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7017 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq889 r) rfl
  let h3 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22979 (r : Model) : Yes (asgn r) (seeds 22979) :=
  moveClause r 22979 (sparseMask 0x160016c347e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7018 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq177 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22981 (r : Model) : Yes (asgn r) (seeds 22981) :=
  moveClause r 22981 (sparseMask 0x6ea06f006fc3480) (by decide +kernel) fun h =>
  let h0 := pos h (eq7019 r) rfl
  let h1 := pos h (eq895 r) rfl
  let h2 := pos h (eq889 r) rfl
  let h3 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22982 (r : Model) : Yes (asgn r) (seeds 22982) :=
  moveClause r 22982 (sparseMask 0x16001683482) (by decide +kernel) fun h =>
  let h0 := pos h (eq7020 r) rfl
  let h1 := pos h (eq181 r) rfl
  let h2 := pos h (eq177 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22985 (r : Model) : Yes (asgn r) (seeds 22985) :=
  moveClause r 22985 (sparseMask 0x7b407b807ca3484) (by decide +kernel) fun h =>
  let h0 := pos h (eq7021 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq989 r) rfl
  let h3 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22986 (r : Model) : Yes (asgn r) (seeds 22986) :=
  moveClause r 22986 (sparseMask 0x7b407b807c43486) (by decide +kernel) fun h =>
  let h0 := pos h (eq7022 r) rfl
  let h1 := pos h (eq995 r) rfl
  let h2 := pos h (eq989 r) rfl
  let h3 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22990 (r : Model) : Yes (asgn r) (seeds 22990) :=
  moveClause r 22990 (sparseMask 0x900090409083488) (by decide +kernel) fun h =>
  let h0 := pos h (eq7023 r) rfl
  let h1 := pos h (eq1157 r) rfl
  let h2 := pos h (eq1155 r) rfl
  let h3 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22991 (r : Model) : Yes (asgn r) (seeds 22991) :=
  moveClause r 22991 (sparseMask 0x9740978097c348a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7024 r) rfl
  let h1 := pos h (eq1215 r) rfl
  let h2 := pos h (eq1213 r) rfl
  let h3 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22995 (r : Model) : Yes (asgn r) (seeds 22995) :=
  moveClause r 22995 (sparseMask 0x2f602fc03020308348c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7025 r) rfl
  let h1 := pos h (eq389 r) rfl
  let h2 := pos h (eq386 r) rfl
  let h3 := pos h (eq383 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22996 (r : Model) : Yes (asgn r) (seeds 22996) :=
  moveClause r 22996 (sparseMask 0x8e00920096009a348e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7026 r) rfl
  let h1 := pos h (eq78 r) rfl
  let h2 := pos h (eq76 r) rfl
  let h3 := pos h (eq74 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22997 (r : Model) : Yes (asgn r) (seeds 22997) :=
  moveClause r 22997 (sparseMask 0x404040a041004163490) (by decide +kernel) fun h =>
  let h0 := pos h (eq7027 r) rfl
  let h1 := pos h (eq524 r) rfl
  let h2 := pos h (eq521 r) rfl
  let h3 := pos h (eq518 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22998 (r : Model) : Yes (asgn r) (seeds 22998) :=
  moveClause r 22998 (sparseMask 0xc800cc00d000d43492) (by decide +kernel) fun h =>
  let h0 := pos h (eq7028 r) rfl
  let h1 := pos h (eq107 r) rfl
  let h2 := pos h (eq105 r) rfl
  let h3 := pos h (eq103 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23002 (r : Model) : Yes (asgn r) (seeds 23002) :=
  moveClause r 23002 (sparseMask 0x50c05120518051e3494) (by decide +kernel) fun h =>
  let h0 := pos h (eq7029 r) rfl
  let h1 := pos h (eq656 r) rfl
  let h2 := pos h (eq653 r) rfl
  let h3 := pos h (eq650 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23003 (r : Model) : Yes (asgn r) (seeds 23003) :=
  moveClause r 23003 (sparseMask 0x1020106010a010e3496) (by decide +kernel) fun h =>
  let h0 := pos h (eq7030 r) rfl
  let h1 := pos h (eq136 r) rfl
  let h2 := pos h (eq134 r) rfl
  let h3 := pos h (eq132 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23007 (r : Model) : Yes (asgn r) (seeds 23007) :=
  moveClause r 23007 (sparseMask 0x60c061206183498) (by decide +kernel) fun h =>
  let h0 := pos h (eq7031 r) rfl
  let h1 := pos h (eq781 r) rfl
  let h2 := pos h (eq778 r) rfl
  let h3 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23008 (r : Model) : Yes (asgn r) (seeds 23008) :=
  moveClause r 23008 (sparseMask 0x1340138013c349a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7032 r) rfl
  let h1 := pos h (eq159 r) rfl
  let h2 := pos h (eq157 r) rfl
  let h3 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23011 (r : Model) : Yes (asgn r) (seeds 23011) :=
  moveClause r 23011 (sparseMask 0x6ea06f006f6349c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7033 r) rfl
  let h1 := pos h (eq892 r) rfl
  let h2 := pos h (eq889 r) rfl
  let h3 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23012 (r : Model) : Yes (asgn r) (seeds 23012) :=
  moveClause r 23012 (sparseMask 0x1600164349e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7034 r) rfl
  let h1 := pos h (eq179 r) rfl
  let h2 := pos h (eq177 r) rfl
  h0 ⟨h1,h2⟩

theorem seed23014 (r : Model) : Yes (asgn r) (seeds 23014) :=
  moveClause r 23014 (sparseMask 0x7b407b807be34a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7035 r) rfl
  let h1 := pos h (eq992 r) rfl
  let h2 := pos h (eq989 r) rfl
  let h3 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23017 (r : Model) : Yes (asgn r) (seeds 23017) :=
  moveClause r 23017 (sparseMask 0x868086c087034a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7036 r) rfl
  let h1 := pos h (eq1081 r) rfl
  let h2 := pos h (eq1079 r) rfl
  let h3 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
