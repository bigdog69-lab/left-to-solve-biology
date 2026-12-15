import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20880 (r : Model) : Yes (asgn r) (seeds 20880) :=
  moveClause r 20880 (sparseMask 0x86a086e2d4e2d50) (by decide +kernel) fun h =>
  let h0 := pos h (eq6081 r) rfl
  let h1 := pos h (eq6080 r) rfl
  let h2 := pos h (eq1080 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20881 (r : Model) : Yes (asgn r) (seeds 20881) :=
  moveClause r 20881 (sparseMask 0x1792d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq6082 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20882 (r : Model) : Yes (asgn r) (seeds 20882) :=
  moveClause r 20882 (sparseMask 0x1532d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq6082 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.2 h1

theorem seed20883 (r : Model) : Yes (asgn r) (seeds 20883) :=
  moveClause r 20883 (sparseMask 0x154017a2d52) (by decide +kernel) fun h =>
  let h0 := pos h (eq6082 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20884 (r : Model) : Yes (asgn r) (seeds 20884) :=
  moveClause r 20884 (sparseMask 0x2d512d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6083 r) rfl
  let h1 := neg h (eq6082 r) rfl
  h0.1 h1

theorem seed20885 (r : Model) : Yes (asgn r) (seeds 20885) :=
  moveClause r 20885 (sparseMask 0x9052d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6083 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.1 h1

theorem seed20886 (r : Model) : Yes (asgn r) (seeds 20886) :=
  moveClause r 20886 (sparseMask 0x9012d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6083 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed20887 (r : Model) : Yes (asgn r) (seeds 20887) :=
  moveClause r 20887 (sparseMask 0x90209062d522d54) (by decide +kernel) fun h =>
  let h0 := pos h (eq6083 r) rfl
  let h1 := pos h (eq6082 r) rfl
  let h2 := pos h (eq1156 r) rfl
  let h3 := pos h (eq1154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20888 (r : Model) : Yes (asgn r) (seeds 20888) :=
  moveClause r 20888 (sparseMask 0x17d2d55) (by decide +kernel) fun h =>
  let h0 := neg h (eq6084 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed20889 (r : Model) : Yes (asgn r) (seeds 20889) :=
  moveClause r 20889 (sparseMask 0x1572d55) (by decide +kernel) fun h =>
  let h0 := neg h (eq6084 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.2 h1

theorem seed20890 (r : Model) : Yes (asgn r) (seeds 20890) :=
  moveClause r 20890 (sparseMask 0x158017e2d56) (by decide +kernel) fun h =>
  let h0 := pos h (eq6084 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20891 (r : Model) : Yes (asgn r) (seeds 20891) :=
  moveClause r 20891 (sparseMask 0x2d552d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6085 r) rfl
  let h1 := neg h (eq6084 r) rfl
  h0.1 h1

theorem seed20892 (r : Model) : Yes (asgn r) (seeds 20892) :=
  moveClause r 20892 (sparseMask 0x9792d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6085 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.1 h1

theorem seed20893 (r : Model) : Yes (asgn r) (seeds 20893) :=
  moveClause r 20893 (sparseMask 0x9752d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6085 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed20894 (r : Model) : Yes (asgn r) (seeds 20894) :=
  moveClause r 20894 (sparseMask 0x976097a2d562d58) (by decide +kernel) fun h =>
  let h0 := pos h (eq6085 r) rfl
  let h1 := pos h (eq6084 r) rfl
  let h2 := pos h (eq1214 r) rfl
  let h3 := pos h (eq1212 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20896 (r : Model) : Yes (asgn r) (seeds 20896) :=
  moveClause r 20896 (sparseMask 0x3a004e2d5a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6086 r) rfl
  let h1 := pos h (eq40 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20897 (r : Model) : Yes (asgn r) (seeds 20897) :=
  moveClause r 20897 (sparseMask 0x2d592d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6087 r) rfl
  let h1 := neg h (eq6086 r) rfl
  h0.1 h1

theorem seed20898 (r : Model) : Yes (asgn r) (seeds 20898) :=
  moveClause r 20898 (sparseMask 0x512d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6087 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.1 h1

theorem seed20899 (r : Model) : Yes (asgn r) (seeds 20899) :=
  moveClause r 20899 (sparseMask 0x3d2d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6087 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed20900 (r : Model) : Yes (asgn r) (seeds 20900) :=
  moveClause r 20900 (sparseMask 0x10001c2d5e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6088 r) rfl
  let h1 := pos h (eq15 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20901 (r : Model) : Yes (asgn r) (seeds 20901) :=
  moveClause r 20901 (sparseMask 0x2d5d2d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6089 r) rfl
  let h1 := neg h (eq6088 r) rfl
  h0.1 h1

theorem seed20902 (r : Model) : Yes (asgn r) (seeds 20902) :=
  moveClause r 20902 (sparseMask 0x1f12d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6089 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.1 h1

theorem seed20903 (r : Model) : Yes (asgn r) (seeds 20903) :=
  moveClause r 20903 (sparseMask 0x1e52d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6089 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed20904 (r : Model) : Yes (asgn r) (seeds 20904) :=
  moveClause r 20904 (sparseMask 0x7d2d61) (by decide +kernel) fun h =>
  let h0 := neg h (eq6090 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed20905 (r : Model) : Yes (asgn r) (seeds 20905) :=
  moveClause r 20905 (sparseMask 0x76007e2d62) (by decide +kernel) fun h =>
  let h0 := pos h (eq6090 r) rfl
  let h1 := pos h (eq64 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20906 (r : Model) : Yes (asgn r) (seeds 20906) :=
  moveClause r 20906 (sparseMask 0x2d612d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6091 r) rfl
  let h1 := neg h (eq6090 r) rfl
  h0.1 h1

theorem seed20907 (r : Model) : Yes (asgn r) (seeds 20907) :=
  moveClause r 20907 (sparseMask 0x3052d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6091 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.1 h1

theorem seed20908 (r : Model) : Yes (asgn r) (seeds 20908) :=
  moveClause r 20908 (sparseMask 0x2f92d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6091 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed20909 (r : Model) : Yes (asgn r) (seeds 20909) :=
  moveClause r 20909 (sparseMask 0x2fa03062d622d64) (by decide +kernel) fun h =>
  let h0 := pos h (eq6091 r) rfl
  let h1 := pos h (eq6090 r) rfl
  let h2 := pos h (eq388 r) rfl
  let h3 := pos h (eq382 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20910 (r : Model) : Yes (asgn r) (seeds 20910) :=
  moveClause r 20910 (sparseMask 0xb000b82d66) (by decide +kernel) fun h =>
  let h0 := pos h (eq6092 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20911 (r : Model) : Yes (asgn r) (seeds 20911) :=
  moveClause r 20911 (sparseMask 0x2d652d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6093 r) rfl
  let h1 := neg h (eq6092 r) rfl
  h0.1 h1

theorem seed20912 (r : Model) : Yes (asgn r) (seeds 20912) :=
  moveClause r 20912 (sparseMask 0x4132d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6093 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.1 h1

theorem seed20913 (r : Model) : Yes (asgn r) (seeds 20913) :=
  moveClause r 20913 (sparseMask 0x4072d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6093 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed20914 (r : Model) : Yes (asgn r) (seeds 20914) :=
  moveClause r 20914 (sparseMask 0xf12d69) (by decide +kernel) fun h =>
  let h0 := neg h (eq6094 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed20915 (r : Model) : Yes (asgn r) (seeds 20915) :=
  moveClause r 20915 (sparseMask 0xe92d69) (by decide +kernel) fun h =>
  let h0 := neg h (eq6094 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed20916 (r : Model) : Yes (asgn r) (seeds 20916) :=
  moveClause r 20916 (sparseMask 0xea00f22d6a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6094 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20917 (r : Model) : Yes (asgn r) (seeds 20917) :=
  moveClause r 20917 (sparseMask 0x2d692d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6095 r) rfl
  let h1 := neg h (eq6094 r) rfl
  h0.1 h1

theorem seed20918 (r : Model) : Yes (asgn r) (seeds 20918) :=
  moveClause r 20918 (sparseMask 0x51b2d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6095 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.1 h1

theorem seed20919 (r : Model) : Yes (asgn r) (seeds 20919) :=
  moveClause r 20919 (sparseMask 0x50f2d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6095 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed20920 (r : Model) : Yes (asgn r) (seeds 20920) :=
  moveClause r 20920 (sparseMask 0x510051c2d6a2d6c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6095 r) rfl
  let h1 := pos h (eq6094 r) rfl
  let h2 := pos h (eq655 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20921 (r : Model) : Yes (asgn r) (seeds 20921) :=
  moveClause r 20921 (sparseMask 0x11c01242d6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6096 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20922 (r : Model) : Yes (asgn r) (seeds 20922) :=
  moveClause r 20922 (sparseMask 0x2d6d2d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6097 r) rfl
  let h1 := neg h (eq6096 r) rfl
  h0.1 h1

theorem seed20923 (r : Model) : Yes (asgn r) (seeds 20923) :=
  moveClause r 20923 (sparseMask 0x6152d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6097 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.1 h1

theorem seed20924 (r : Model) : Yes (asgn r) (seeds 20924) :=
  moveClause r 20924 (sparseMask 0x6092d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6097 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed20925 (r : Model) : Yes (asgn r) (seeds 20925) :=
  moveClause r 20925 (sparseMask 0x1752d71) (by decide +kernel) fun h =>
  let h0 := neg h (eq6098 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20926 (r : Model) : Yes (asgn r) (seeds 20926) :=
  moveClause r 20926 (sparseMask 0x14c01762d72) (by decide +kernel) fun h =>
  let h0 := pos h (eq6098 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20927 (r : Model) : Yes (asgn r) (seeds 20927) :=
  moveClause r 20927 (sparseMask 0x2d712d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6099 r) rfl
  let h1 := neg h (eq6098 r) rfl
  h0.1 h1

theorem seed20928 (r : Model) : Yes (asgn r) (seeds 20928) :=
  moveClause r 20928 (sparseMask 0x7bb2d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6099 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.1 h1

theorem seed20929 (r : Model) : Yes (asgn r) (seeds 20929) :=
  moveClause r 20929 (sparseMask 0x7b52d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6099 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed20930 (r : Model) : Yes (asgn r) (seeds 20930) :=
  moveClause r 20930 (sparseMask 0x7b607bc2d722d74) (by decide +kernel) fun h =>
  let h0 := pos h (eq6099 r) rfl
  let h1 := pos h (eq6098 r) rfl
  let h2 := pos h (eq991 r) rfl
  let h3 := pos h (eq988 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20931 (r : Model) : Yes (asgn r) (seeds 20931) :=
  moveClause r 20931 (sparseMask 0x154019a2d76) (by decide +kernel) fun h =>
  let h0 := pos h (eq6100 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20932 (r : Model) : Yes (asgn r) (seeds 20932) :=
  moveClause r 20932 (sparseMask 0x2d752d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6101 r) rfl
  let h1 := neg h (eq6100 r) rfl
  h0.1 h1

theorem seed20933 (r : Model) : Yes (asgn r) (seeds 20933) :=
  moveClause r 20933 (sparseMask 0x9092d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6101 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.1 h1

theorem seed20934 (r : Model) : Yes (asgn r) (seeds 20934) :=
  moveClause r 20934 (sparseMask 0x9012d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6101 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed20935 (r : Model) : Yes (asgn r) (seeds 20935) :=
  moveClause r 20935 (sparseMask 0x158019e2d7a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6102 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20936 (r : Model) : Yes (asgn r) (seeds 20936) :=
  moveClause r 20936 (sparseMask 0x2d792d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6103 r) rfl
  let h1 := neg h (eq6102 r) rfl
  h0.1 h1

theorem seed20937 (r : Model) : Yes (asgn r) (seeds 20937) :=
  moveClause r 20937 (sparseMask 0x97d2d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6103 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.1 h1

theorem seed20938 (r : Model) : Yes (asgn r) (seeds 20938) :=
  moveClause r 20938 (sparseMask 0x9752d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6103 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed20940 (r : Model) : Yes (asgn r) (seeds 20940) :=
  moveClause r 20940 (sparseMask 0x3a00582d7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6104 r) rfl
  let h1 := pos h (eq45 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20941 (r : Model) : Yes (asgn r) (seeds 20941) :=
  moveClause r 20941 (sparseMask 0x2d7d2d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6105 r) rfl
  let h1 := neg h (eq6104 r) rfl
  h0.1 h1

theorem seed20942 (r : Model) : Yes (asgn r) (seeds 20942) :=
  moveClause r 20942 (sparseMask 0x5b2d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6105 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.1 h1

theorem seed20943 (r : Model) : Yes (asgn r) (seeds 20943) :=
  moveClause r 20943 (sparseMask 0x3d2d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6105 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed20944 (r : Model) : Yes (asgn r) (seeds 20944) :=
  moveClause r 20944 (sparseMask 0x1000222d82) (by decide +kernel) fun h =>
  let h0 := pos h (eq6106 r) rfl
  let h1 := pos h (eq18 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20945 (r : Model) : Yes (asgn r) (seeds 20945) :=
  moveClause r 20945 (sparseMask 0x2d812d83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6107 r) rfl
  let h1 := neg h (eq6106 r) rfl
  h0.1 h1

theorem seed20946 (r : Model) : Yes (asgn r) (seeds 20946) :=
  moveClause r 20946 (sparseMask 0x1f72d83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6107 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.1 h1

theorem seed20947 (r : Model) : Yes (asgn r) (seeds 20947) :=
  moveClause r 20947 (sparseMask 0x1e52d83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6107 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed20948 (r : Model) : Yes (asgn r) (seeds 20948) :=
  moveClause r 20948 (sparseMask 0x7600822d86) (by decide +kernel) fun h =>
  let h0 := pos h (eq6108 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20949 (r : Model) : Yes (asgn r) (seeds 20949) :=
  moveClause r 20949 (sparseMask 0x2d852d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6109 r) rfl
  let h1 := neg h (eq6108 r) rfl
  h0.1 h1

theorem seed20950 (r : Model) : Yes (asgn r) (seeds 20950) :=
  moveClause r 20950 (sparseMask 0x30b2d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6109 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.1 h1

theorem seed20951 (r : Model) : Yes (asgn r) (seeds 20951) :=
  moveClause r 20951 (sparseMask 0x2f92d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6109 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed20952 (r : Model) : Yes (asgn r) (seeds 20952) :=
  moveClause r 20952 (sparseMask 0xb000bc2d8a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6110 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20953 (r : Model) : Yes (asgn r) (seeds 20953) :=
  moveClause r 20953 (sparseMask 0x2d892d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6111 r) rfl
  let h1 := neg h (eq6110 r) rfl
  h0.1 h1

theorem seed20954 (r : Model) : Yes (asgn r) (seeds 20954) :=
  moveClause r 20954 (sparseMask 0x4192d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6111 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.1 h1

theorem seed20955 (r : Model) : Yes (asgn r) (seeds 20955) :=
  moveClause r 20955 (sparseMask 0x4072d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6111 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed20956 (r : Model) : Yes (asgn r) (seeds 20956) :=
  moveClause r 20956 (sparseMask 0xea00f62d8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6112 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20957 (r : Model) : Yes (asgn r) (seeds 20957) :=
  moveClause r 20957 (sparseMask 0x2d8d2d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6113 r) rfl
  let h1 := neg h (eq6112 r) rfl
  h0.1 h1

theorem seed20958 (r : Model) : Yes (asgn r) (seeds 20958) :=
  moveClause r 20958 (sparseMask 0x5212d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6113 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.1 h1

theorem seed20959 (r : Model) : Yes (asgn r) (seeds 20959) :=
  moveClause r 20959 (sparseMask 0x50f2d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6113 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed20960 (r : Model) : Yes (asgn r) (seeds 20960) :=
  moveClause r 20960 (sparseMask 0x11c01282d92) (by decide +kernel) fun h =>
  let h0 := pos h (eq6114 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20961 (r : Model) : Yes (asgn r) (seeds 20961) :=
  moveClause r 20961 (sparseMask 0x2d912d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6115 r) rfl
  let h1 := neg h (eq6114 r) rfl
  h0.1 h1

theorem seed20962 (r : Model) : Yes (asgn r) (seeds 20962) :=
  moveClause r 20962 (sparseMask 0x61b2d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6115 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.1 h1

theorem seed20963 (r : Model) : Yes (asgn r) (seeds 20963) :=
  moveClause r 20963 (sparseMask 0x6092d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6115 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed20964 (r : Model) : Yes (asgn r) (seeds 20964) :=
  moveClause r 20964 (sparseMask 0x1792d95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6116 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20965 (r : Model) : Yes (asgn r) (seeds 20965) :=
  moveClause r 20965 (sparseMask 0x14b2d95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6116 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.2 h1

theorem seed20966 (r : Model) : Yes (asgn r) (seeds 20966) :=
  moveClause r 20966 (sparseMask 0x14c017a2d96) (by decide +kernel) fun h =>
  let h0 := pos h (eq6116 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20967 (r : Model) : Yes (asgn r) (seeds 20967) :=
  moveClause r 20967 (sparseMask 0x2d952d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6117 r) rfl
  let h1 := neg h (eq6116 r) rfl
  h0.1 h1

theorem seed20968 (r : Model) : Yes (asgn r) (seeds 20968) :=
  moveClause r 20968 (sparseMask 0x7c12d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6117 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.1 h1

theorem seed20969 (r : Model) : Yes (asgn r) (seeds 20969) :=
  moveClause r 20969 (sparseMask 0x7b52d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6117 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed20970 (r : Model) : Yes (asgn r) (seeds 20970) :=
  moveClause r 20970 (sparseMask 0x150019a2d9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6118 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20971 (r : Model) : Yes (asgn r) (seeds 20971) :=
  moveClause r 20971 (sparseMask 0x2d992d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6119 r) rfl
  let h1 := neg h (eq6118 r) rfl
  h0.1 h1

theorem seed20972 (r : Model) : Yes (asgn r) (seeds 20972) :=
  moveClause r 20972 (sparseMask 0x8732d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6119 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.1 h1

theorem seed20973 (r : Model) : Yes (asgn r) (seeds 20973) :=
  moveClause r 20973 (sparseMask 0x8692d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6119 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed20974 (r : Model) : Yes (asgn r) (seeds 20974) :=
  moveClause r 20974 (sparseMask 0x15801b82d9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6120 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20975 (r : Model) : Yes (asgn r) (seeds 20975) :=
  moveClause r 20975 (sparseMask 0x2d9d2d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6121 r) rfl
  let h1 := neg h (eq6120 r) rfl
  h0.1 h1

theorem seed20976 (r : Model) : Yes (asgn r) (seeds 20976) :=
  moveClause r 20976 (sparseMask 0x9812d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6121 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.1 h1

theorem seed20977 (r : Model) : Yes (asgn r) (seeds 20977) :=
  moveClause r 20977 (sparseMask 0x9752d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6121 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed20979 (r : Model) : Yes (asgn r) (seeds 20979) :=
  moveClause r 20979 (sparseMask 0x392da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6122 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed20980 (r : Model) : Yes (asgn r) (seeds 20980) :=
  moveClause r 20980 (sparseMask 0x3a00622da2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6122 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20981 (r : Model) : Yes (asgn r) (seeds 20981) :=
  moveClause r 20981 (sparseMask 0x2da12da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6123 r) rfl
  let h1 := neg h (eq6122 r) rfl
  h0.1 h1

theorem seed20982 (r : Model) : Yes (asgn r) (seeds 20982) :=
  moveClause r 20982 (sparseMask 0x652da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6123 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.1 h1

theorem seed20983 (r : Model) : Yes (asgn r) (seeds 20983) :=
  moveClause r 20983 (sparseMask 0x3d2da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6123 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed20984 (r : Model) : Yes (asgn r) (seeds 20984) :=
  moveClause r 20984 (sparseMask 0x3e00662da22da4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6123 r) rfl
  let h1 := pos h (eq6122 r) rfl
  let h2 := pos h (eq52 r) rfl
  let h3 := pos h (eq32 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20985 (r : Model) : Yes (asgn r) (seeds 20985) :=
  moveClause r 20985 (sparseMask 0x1000282da6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6124 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20986 (r : Model) : Yes (asgn r) (seeds 20986) :=
  moveClause r 20986 (sparseMask 0x2da52da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6125 r) rfl
  let h1 := neg h (eq6124 r) rfl
  h0.1 h1

theorem seed20987 (r : Model) : Yes (asgn r) (seeds 20987) :=
  moveClause r 20987 (sparseMask 0x1fd2da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6125 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.1 h1

theorem seed20988 (r : Model) : Yes (asgn r) (seeds 20988) :=
  moveClause r 20988 (sparseMask 0x1e52da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6125 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed20989 (r : Model) : Yes (asgn r) (seeds 20989) :=
  moveClause r 20989 (sparseMask 0x7600862daa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6126 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20990 (r : Model) : Yes (asgn r) (seeds 20990) :=
  moveClause r 20990 (sparseMask 0x2da92dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6127 r) rfl
  let h1 := neg h (eq6126 r) rfl
  h0.1 h1

theorem seed20991 (r : Model) : Yes (asgn r) (seeds 20991) :=
  moveClause r 20991 (sparseMask 0x3112dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6127 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.1 h1

theorem seed20992 (r : Model) : Yes (asgn r) (seeds 20992) :=
  moveClause r 20992 (sparseMask 0x2f92dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6127 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed20993 (r : Model) : Yes (asgn r) (seeds 20993) :=
  moveClause r 20993 (sparseMask 0xbf2dad) (by decide +kernel) fun h =>
  let h0 := neg h (eq6128 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed20994 (r : Model) : Yes (asgn r) (seeds 20994) :=
  moveClause r 20994 (sparseMask 0xaf2dad) (by decide +kernel) fun h =>
  let h0 := neg h (eq6128 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed20995 (r : Model) : Yes (asgn r) (seeds 20995) :=
  moveClause r 20995 (sparseMask 0xb000c02dae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6128 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20996 (r : Model) : Yes (asgn r) (seeds 20996) :=
  moveClause r 20996 (sparseMask 0x2dad2daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6129 r) rfl
  let h1 := neg h (eq6128 r) rfl
  h0.1 h1

theorem seed20997 (r : Model) : Yes (asgn r) (seeds 20997) :=
  moveClause r 20997 (sparseMask 0x41f2daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6129 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.1 h1

theorem seed20998 (r : Model) : Yes (asgn r) (seeds 20998) :=
  moveClause r 20998 (sparseMask 0x4072daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6129 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed20999 (r : Model) : Yes (asgn r) (seeds 20999) :=
  moveClause r 20999 (sparseMask 0x40804202dae2db0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6129 r) rfl
  let h1 := pos h (eq6128 r) rfl
  let h2 := pos h (eq529 r) rfl
  let h3 := pos h (eq517 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21000 (r : Model) : Yes (asgn r) (seeds 21000) :=
  moveClause r 21000 (sparseMask 0xf92db1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6130 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed21001 (r : Model) : Yes (asgn r) (seeds 21001) :=
  moveClause r 21001 (sparseMask 0xea00fa2db2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6130 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21002 (r : Model) : Yes (asgn r) (seeds 21002) :=
  moveClause r 21002 (sparseMask 0x2db12db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6131 r) rfl
  let h1 := neg h (eq6130 r) rfl
  h0.1 h1

theorem seed21003 (r : Model) : Yes (asgn r) (seeds 21003) :=
  moveClause r 21003 (sparseMask 0x5272db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6131 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.1 h1

theorem seed21004 (r : Model) : Yes (asgn r) (seeds 21004) :=
  moveClause r 21004 (sparseMask 0x50f2db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6131 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed21005 (r : Model) : Yes (asgn r) (seeds 21005) :=
  moveClause r 21005 (sparseMask 0x51005282db22db4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6131 r) rfl
  let h1 := pos h (eq6130 r) rfl
  let h2 := pos h (eq661 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21006 (r : Model) : Yes (asgn r) (seeds 21006) :=
  moveClause r 21006 (sparseMask 0x11c012c2db6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6132 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21007 (r : Model) : Yes (asgn r) (seeds 21007) :=
  moveClause r 21007 (sparseMask 0x2db52db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6133 r) rfl
  let h1 := neg h (eq6132 r) rfl
  h0.1 h1

theorem seed21008 (r : Model) : Yes (asgn r) (seeds 21008) :=
  moveClause r 21008 (sparseMask 0x6212db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6133 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.1 h1

theorem seed21009 (r : Model) : Yes (asgn r) (seeds 21009) :=
  moveClause r 21009 (sparseMask 0x6092db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6133 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed21010 (r : Model) : Yes (asgn r) (seeds 21010) :=
  moveClause r 21010 (sparseMask 0x14c017e2dba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6134 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21011 (r : Model) : Yes (asgn r) (seeds 21011) :=
  moveClause r 21011 (sparseMask 0x2db92dbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6135 r) rfl
  let h1 := neg h (eq6134 r) rfl
  h0.1 h1

theorem seed21012 (r : Model) : Yes (asgn r) (seeds 21012) :=
  moveClause r 21012 (sparseMask 0x7c72dbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6135 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.1 h1

theorem seed21013 (r : Model) : Yes (asgn r) (seeds 21013) :=
  moveClause r 21013 (sparseMask 0x7b52dbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6135 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed21014 (r : Model) : Yes (asgn r) (seeds 21014) :=
  moveClause r 21014 (sparseMask 0x19d2dbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6136 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed21015 (r : Model) : Yes (asgn r) (seeds 21015) :=
  moveClause r 21015 (sparseMask 0x14f2dbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6136 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.2 h1

theorem seed21016 (r : Model) : Yes (asgn r) (seeds 21016) :=
  moveClause r 21016 (sparseMask 0x150019e2dbe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6136 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21017 (r : Model) : Yes (asgn r) (seeds 21017) :=
  moveClause r 21017 (sparseMask 0x2dbd2dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6137 r) rfl
  let h1 := neg h (eq6136 r) rfl
  h0.1 h1

theorem seed21018 (r : Model) : Yes (asgn r) (seeds 21018) :=
  moveClause r 21018 (sparseMask 0x8792dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6137 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.1 h1

theorem seed21019 (r : Model) : Yes (asgn r) (seeds 21019) :=
  moveClause r 21019 (sparseMask 0x8692dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6137 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed21020 (r : Model) : Yes (asgn r) (seeds 21020) :=
  moveClause r 21020 (sparseMask 0x86a087a2dbe2dc0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6137 r) rfl
  let h1 := pos h (eq6136 r) rfl
  let h2 := pos h (eq1086 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21021 (r : Model) : Yes (asgn r) (seeds 21021) :=
  moveClause r 21021 (sparseMask 0x1b72dc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6138 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed21022 (r : Model) : Yes (asgn r) (seeds 21022) :=
  moveClause r 21022 (sparseMask 0x15401b82dc2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6138 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21023 (r : Model) : Yes (asgn r) (seeds 21023) :=
  moveClause r 21023 (sparseMask 0x2dc12dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6139 r) rfl
  let h1 := neg h (eq6138 r) rfl
  h0.1 h1

theorem seed21024 (r : Model) : Yes (asgn r) (seeds 21024) :=
  moveClause r 21024 (sparseMask 0x90f2dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6139 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.1 h1

theorem seed21025 (r : Model) : Yes (asgn r) (seeds 21025) :=
  moveClause r 21025 (sparseMask 0x9012dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6139 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed21026 (r : Model) : Yes (asgn r) (seeds 21026) :=
  moveClause r 21026 (sparseMask 0x90209102dc22dc4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6139 r) rfl
  let h1 := pos h (eq6138 r) rfl
  let h2 := pos h (eq1161 r) rfl
  let h3 := pos h (eq1154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21028 (r : Model) : Yes (asgn r) (seeds 21028) :=
  moveClause r 21028 (sparseMask 0x4d2dc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6140 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed21029 (r : Model) : Yes (asgn r) (seeds 21029) :=
  moveClause r 21029 (sparseMask 0x432dc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6140 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed21030 (r : Model) : Yes (asgn r) (seeds 21030) :=
  moveClause r 21030 (sparseMask 0x44004e2dc6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6140 r) rfl
  let h1 := pos h (eq40 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21031 (r : Model) : Yes (asgn r) (seeds 21031) :=
  moveClause r 21031 (sparseMask 0x2dc52dc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6141 r) rfl
  let h1 := neg h (eq6140 r) rfl
  h0.1 h1

theorem seed21032 (r : Model) : Yes (asgn r) (seeds 21032) :=
  moveClause r 21032 (sparseMask 0x512dc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6141 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.1 h1

theorem seed21033 (r : Model) : Yes (asgn r) (seeds 21033) :=
  moveClause r 21033 (sparseMask 0x472dc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6141 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed21034 (r : Model) : Yes (asgn r) (seeds 21034) :=
  moveClause r 21034 (sparseMask 0x4800522dc62dc8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6141 r) rfl
  let h1 := pos h (eq6140 r) rfl
  let h2 := pos h (eq42 r) rfl
  let h3 := pos h (eq37 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21035 (r : Model) : Yes (asgn r) (seeds 21035) :=
  moveClause r 21035 (sparseMask 0x1b2dc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6142 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed21036 (r : Model) : Yes (asgn r) (seeds 21036) :=
  moveClause r 21036 (sparseMask 0x152dc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6142 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed21037 (r : Model) : Yes (asgn r) (seeds 21037) :=
  moveClause r 21037 (sparseMask 0x16001c2dca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6142 r) rfl
  let h1 := pos h (eq15 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21038 (r : Model) : Yes (asgn r) (seeds 21038) :=
  moveClause r 21038 (sparseMask 0x2dc92dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6143 r) rfl
  let h1 := neg h (eq6142 r) rfl
  h0.1 h1

theorem seed21039 (r : Model) : Yes (asgn r) (seeds 21039) :=
  moveClause r 21039 (sparseMask 0x1f12dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6143 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.1 h1

theorem seed21040 (r : Model) : Yes (asgn r) (seeds 21040) :=
  moveClause r 21040 (sparseMask 0x1eb2dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6143 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed21041 (r : Model) : Yes (asgn r) (seeds 21041) :=
  moveClause r 21041 (sparseMask 0x1ec01f22dca2dcc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6143 r) rfl
  let h1 := pos h (eq6142 r) rfl
  let h2 := pos h (eq250 r) rfl
  let h3 := pos h (eq247 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21042 (r : Model) : Yes (asgn r) (seeds 21042) :=
  moveClause r 21042 (sparseMask 0x7d2dcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6144 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed21043 (r : Model) : Yes (asgn r) (seeds 21043) :=
  moveClause r 21043 (sparseMask 0x792dcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6144 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed21044 (r : Model) : Yes (asgn r) (seeds 21044) :=
  moveClause r 21044 (sparseMask 0x7a007e2dce) (by decide +kernel) fun h =>
  let h0 := pos h (eq6144 r) rfl
  let h1 := pos h (eq64 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21045 (r : Model) : Yes (asgn r) (seeds 21045) :=
  moveClause r 21045 (sparseMask 0x2dcd2dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6145 r) rfl
  let h1 := neg h (eq6144 r) rfl
  h0.1 h1

theorem seed21046 (r : Model) : Yes (asgn r) (seeds 21046) :=
  moveClause r 21046 (sparseMask 0x3052dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6145 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.1 h1

theorem seed21047 (r : Model) : Yes (asgn r) (seeds 21047) :=
  moveClause r 21047 (sparseMask 0x2ff2dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6145 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed21048 (r : Model) : Yes (asgn r) (seeds 21048) :=
  moveClause r 21048 (sparseMask 0x30003062dce2dd0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6145 r) rfl
  let h1 := pos h (eq6144 r) rfl
  let h2 := pos h (eq388 r) rfl
  let h3 := pos h (eq385 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21049 (r : Model) : Yes (asgn r) (seeds 21049) :=
  moveClause r 21049 (sparseMask 0xb72dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6146 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed21050 (r : Model) : Yes (asgn r) (seeds 21050) :=
  moveClause r 21050 (sparseMask 0xb32dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6146 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed21051 (r : Model) : Yes (asgn r) (seeds 21051) :=
  moveClause r 21051 (sparseMask 0xb400b82dd2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6146 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21052 (r : Model) : Yes (asgn r) (seeds 21052) :=
  moveClause r 21052 (sparseMask 0x2dd12dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6147 r) rfl
  let h1 := neg h (eq6146 r) rfl
  h0.1 h1

theorem seed21053 (r : Model) : Yes (asgn r) (seeds 21053) :=
  moveClause r 21053 (sparseMask 0x4132dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6147 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.1 h1

theorem seed21054 (r : Model) : Yes (asgn r) (seeds 21054) :=
  moveClause r 21054 (sparseMask 0x40d2dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6147 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed21055 (r : Model) : Yes (asgn r) (seeds 21055) :=
  moveClause r 21055 (sparseMask 0x40e04142dd22dd4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6147 r) rfl
  let h1 := pos h (eq6146 r) rfl
  let h2 := pos h (eq523 r) rfl
  let h3 := pos h (eq520 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21056 (r : Model) : Yes (asgn r) (seeds 21056) :=
  moveClause r 21056 (sparseMask 0xf12dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6148 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed21057 (r : Model) : Yes (asgn r) (seeds 21057) :=
  moveClause r 21057 (sparseMask 0xed2dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6148 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed21058 (r : Model) : Yes (asgn r) (seeds 21058) :=
  moveClause r 21058 (sparseMask 0xee00f22dd6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6148 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21059 (r : Model) : Yes (asgn r) (seeds 21059) :=
  moveClause r 21059 (sparseMask 0x2dd52dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6149 r) rfl
  let h1 := neg h (eq6148 r) rfl
  h0.1 h1

end ElevenFiveSAT
