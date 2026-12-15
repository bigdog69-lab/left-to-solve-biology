import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4860 (r : Model) : Yes (asgn r) (seeds 4860) :=
  moveClause r 4860 (sparseMask 0x1140be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1524 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed4864 (r : Model) : Yes (asgn r) (seeds 4864) :=
  moveClause r 4864 (sparseMask 0x440be7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1525 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4865 (r : Model) : Yes (asgn r) (seeds 4865) :=
  moveClause r 4865 (sparseMask 0x4e0be9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1526 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4866 (r : Model) : Yes (asgn r) (seeds 4866) :=
  moveClause r 4866 (sparseMask 0x580beb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1527 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4867 (r : Model) : Yes (asgn r) (seeds 4867) :=
  moveClause r 4867 (sparseMask 0x620bed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1528 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4871 (r : Model) : Yes (asgn r) (seeds 4871) :=
  moveClause r 4871 (sparseMask 0x14f0bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1529 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed4872 (r : Model) : Yes (asgn r) (seeds 4872) :=
  moveClause r 4872 (sparseMask 0x4e0bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1529 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4873 (r : Model) : Yes (asgn r) (seeds 4873) :=
  moveClause r 4873 (sparseMask 0x1840bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1529 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed4874 (r : Model) : Yes (asgn r) (seeds 4874) :=
  moveClause r 4874 (sparseMask 0x580bf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1530 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4875 (r : Model) : Yes (asgn r) (seeds 4875) :=
  moveClause r 4875 (sparseMask 0x1880bf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1530 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed4876 (r : Model) : Yes (asgn r) (seeds 4876) :=
  moveClause r 4876 (sparseMask 0x620bf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1531 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4877 (r : Model) : Yes (asgn r) (seeds 4877) :=
  moveClause r 4877 (sparseMask 0x18c0bf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1531 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed4879 (r : Model) : Yes (asgn r) (seeds 4879) :=
  moveClause r 4879 (sparseMask 0x7820bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1532 r) rfl
  let h1 := pos h (eq962 r) rfl
  h1 h0.1

theorem seed4880 (r : Model) : Yes (asgn r) (seeds 4880) :=
  moveClause r 4880 (sparseMask 0x83e0bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1532 r) rfl
  let h1 := pos h (eq1056 r) rfl
  h1 h0.2

theorem seed4881 (r : Model) : Yes (asgn r) (seeds 4881) :=
  moveClause r 4881 (sparseMask 0x781083d0bf6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1532 r) rfl
  let h1 := neg h (eq962 r) rfl
  let h2 := neg h (eq1056 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4883 (r : Model) : Yes (asgn r) (seeds 4883) :=
  moveClause r 4883 (sparseMask 0x3b019106f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 6 8 h0 h1 h2

theorem seed4885 (r : Model) : Yes (asgn r) (seeds 4885) :=
  moveClause r 4885 (sparseMask 0x1530bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1533 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed4886 (r : Model) : Yes (asgn r) (seeds 4886) :=
  moveClause r 4886 (sparseMask 0x1a40bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1533 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4887 (r : Model) : Yes (asgn r) (seeds 4887) :=
  moveClause r 4887 (sparseMask 0x1570bf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1534 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed4888 (r : Model) : Yes (asgn r) (seeds 4888) :=
  moveClause r 4888 (sparseMask 0x620bf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1534 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4890 (r : Model) : Yes (asgn r) (seeds 4890) :=
  moveClause r 4890 (sparseMask 0x7920bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1535 r) rfl
  let h1 := pos h (eq970 r) rfl
  h1 h0.1

theorem seed4891 (r : Model) : Yes (asgn r) (seeds 4891) :=
  moveClause r 4891 (sparseMask 0x8e40bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1535 r) rfl
  let h1 := pos h (eq1139 r) rfl
  h1 h0.2

theorem seed4892 (r : Model) : Yes (asgn r) (seeds 4892) :=
  moveClause r 4892 (sparseMask 0x79108e30bfc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1535 r) rfl
  let h1 := neg h (eq970 r) rfl
  let h2 := neg h (eq1139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4894 (r : Model) : Yes (asgn r) (seeds 4894) :=
  moveClause r 4894 (sparseMask 0x3b01ad06f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.triangle 0 6 9 h0 h1 h2

theorem seed4896 (r : Model) : Yes (asgn r) (seeds 4896) :=
  moveClause r 4896 (sparseMask 0x1570bfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1536 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed4897 (r : Model) : Yes (asgn r) (seeds 4897) :=
  moveClause r 4897 (sparseMask 0x620bfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1536 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4899 (r : Model) : Yes (asgn r) (seeds 4899) :=
  moveClause r 4899 (sparseMask 0x79d0bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1537 r) rfl
  let h1 := neg h (eq976 r) rfl
  h0.1 h1

theorem seed4900 (r : Model) : Yes (asgn r) (seeds 4900) :=
  moveClause r 4900 (sparseMask 0x9620bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1537 r) rfl
  let h1 := pos h (eq1202 r) rfl
  h1 h0.2

theorem seed4901 (r : Model) : Yes (asgn r) (seeds 4901) :=
  moveClause r 4901 (sparseMask 0x79e09610c00) (by decide +kernel) fun h =>
  let h0 := pos h (eq1537 r) rfl
  let h1 := pos h (eq976 r) rfl
  let h2 := neg h (eq1202 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4907 (r : Model) : Yes (asgn r) (seeds 4907) :=
  moveClause r 4907 (sparseMask 0x2e0c01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1538 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed4908 (r : Model) : Yes (asgn r) (seeds 4908) :=
  moveClause r 4908 (sparseMask 0x380c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1539 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed4909 (r : Model) : Yes (asgn r) (seeds 4909) :=
  moveClause r 4909 (sparseMask 0x4c0c05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1540 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed4910 (r : Model) : Yes (asgn r) (seeds 4910) :=
  moveClause r 4910 (sparseMask 0x1790c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1541 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed4911 (r : Model) : Yes (asgn r) (seeds 4911) :=
  moveClause r 4911 (sparseMask 0x560c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1541 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed4912 (r : Model) : Yes (asgn r) (seeds 4912) :=
  moveClause r 4912 (sparseMask 0x580c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1541 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed4913 (r : Model) : Yes (asgn r) (seeds 4913) :=
  moveClause r 4913 (sparseMask 0x17d0c09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1542 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed4914 (r : Model) : Yes (asgn r) (seeds 4914) :=
  moveClause r 4914 (sparseMask 0x620c09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1542 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed4916 (r : Model) : Yes (asgn r) (seeds 4916) :=
  moveClause r 4916 (sparseMask 0x16f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1543 r) rfl
  let h1 := neg h (eq185 r) rfl
  h0.1 h1

theorem seed4917 (r : Model) : Yes (asgn r) (seeds 4917) :=
  moveClause r 4917 (sparseMask 0x440c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1543 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed4918 (r : Model) : Yes (asgn r) (seeds 4918) :=
  moveClause r 4918 (sparseMask 0x4301700c0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1543 r) rfl
  let h1 := pos h (eq185 r) rfl
  let h2 := neg h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4920 (r : Model) : Yes (asgn r) (seeds 4920) :=
  moveClause r 4920 (sparseMask 0x45006f03a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 7 2 h0 h1 h2

theorem seed4922 (r : Model) : Yes (asgn r) (seeds 4922) :=
  moveClause r 4922 (sparseMask 0x8c0c0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1544 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed4923 (r : Model) : Yes (asgn r) (seeds 4923) :=
  moveClause r 4923 (sparseMask 0x900c0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1545 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed4924 (r : Model) : Yes (asgn r) (seeds 4924) :=
  moveClause r 4924 (sparseMask 0x1750c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1546 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed4925 (r : Model) : Yes (asgn r) (seeds 4925) :=
  moveClause r 4925 (sparseMask 0x4e0c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1546 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4926 (r : Model) : Yes (asgn r) (seeds 4926) :=
  moveClause r 4926 (sparseMask 0x980c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1546 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed4927 (r : Model) : Yes (asgn r) (seeds 4927) :=
  moveClause r 4927 (sparseMask 0x1790c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1547 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed4928 (r : Model) : Yes (asgn r) (seeds 4928) :=
  moveClause r 4928 (sparseMask 0x580c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1547 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4929 (r : Model) : Yes (asgn r) (seeds 4929) :=
  moveClause r 4929 (sparseMask 0x9c0c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1547 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed4930 (r : Model) : Yes (asgn r) (seeds 4930) :=
  moveClause r 4930 (sparseMask 0x17d0c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1548 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed4931 (r : Model) : Yes (asgn r) (seeds 4931) :=
  moveClause r 4931 (sparseMask 0xa00c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1548 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed4934 (r : Model) : Yes (asgn r) (seeds 4934) :=
  moveClause r 4934 (sparseMask 0x4500a904b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 7 3 h0 h1 h2

theorem seed4936 (r : Model) : Yes (asgn r) (seeds 4936) :=
  moveClause r 4936 (sparseMask 0x11f0c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1549 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed4937 (r : Model) : Yes (asgn r) (seeds 4937) :=
  moveClause r 4937 (sparseMask 0x300c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1549 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4938 (r : Model) : Yes (asgn r) (seeds 4938) :=
  moveClause r 4938 (sparseMask 0x14b0c19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1550 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed4939 (r : Model) : Yes (asgn r) (seeds 4939) :=
  moveClause r 4939 (sparseMask 0x3a0c19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1550 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4940 (r : Model) : Yes (asgn r) (seeds 4940) :=
  moveClause r 4940 (sparseMask 0x4e0c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1551 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4941 (r : Model) : Yes (asgn r) (seeds 4941) :=
  moveClause r 4941 (sparseMask 0xd20c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1551 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed4942 (r : Model) : Yes (asgn r) (seeds 4942) :=
  moveClause r 4942 (sparseMask 0x580c1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1552 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4943 (r : Model) : Yes (asgn r) (seeds 4943) :=
  moveClause r 4943 (sparseMask 0xd60c1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1552 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed4944 (r : Model) : Yes (asgn r) (seeds 4944) :=
  moveClause r 4944 (sparseMask 0x620c1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1553 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4947 (r : Model) : Yes (asgn r) (seeds 4947) :=
  moveClause r 4947 (sparseMask 0x4500e305b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 7 4 h0 h1 h2

theorem seed4949 (r : Model) : Yes (asgn r) (seeds 4949) :=
  moveClause r 4949 (sparseMask 0x11f0c21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1554 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed4950 (r : Model) : Yes (asgn r) (seeds 4950) :=
  moveClause r 4950 (sparseMask 0x300c21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1554 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4951 (r : Model) : Yes (asgn r) (seeds 4951) :=
  moveClause r 4951 (sparseMask 0x14b0c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1555 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed4952 (r : Model) : Yes (asgn r) (seeds 4952) :=
  moveClause r 4952 (sparseMask 0x3a0c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1555 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4953 (r : Model) : Yes (asgn r) (seeds 4953) :=
  moveClause r 4953 (sparseMask 0x1040c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1555 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed4954 (r : Model) : Yes (asgn r) (seeds 4954) :=
  moveClause r 4954 (sparseMask 0x10c0c25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1556 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed4955 (r : Model) : Yes (asgn r) (seeds 4955) :=
  moveClause r 4955 (sparseMask 0x1790c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1557 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed4956 (r : Model) : Yes (asgn r) (seeds 4956) :=
  moveClause r 4956 (sparseMask 0x1100c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1557 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed4957 (r : Model) : Yes (asgn r) (seeds 4957) :=
  moveClause r 4957 (sparseMask 0x17d0c29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1558 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed4958 (r : Model) : Yes (asgn r) (seeds 4958) :=
  moveClause r 4958 (sparseMask 0x1140c29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1558 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed4962 (r : Model) : Yes (asgn r) (seeds 4962) :=
  moveClause r 4962 (sparseMask 0x14b0c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1559 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed4963 (r : Model) : Yes (asgn r) (seeds 4963) :=
  moveClause r 4963 (sparseMask 0x1320c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1559 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed4964 (r : Model) : Yes (asgn r) (seeds 4964) :=
  moveClause r 4964 (sparseMask 0x4e0c2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1560 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4965 (r : Model) : Yes (asgn r) (seeds 4965) :=
  moveClause r 4965 (sparseMask 0x13a0c2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1560 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed4966 (r : Model) : Yes (asgn r) (seeds 4966) :=
  moveClause r 4966 (sparseMask 0x1790c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1561 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed4967 (r : Model) : Yes (asgn r) (seeds 4967) :=
  moveClause r 4967 (sparseMask 0x580c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1561 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4968 (r : Model) : Yes (asgn r) (seeds 4968) :=
  moveClause r 4968 (sparseMask 0x13e0c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1561 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed4969 (r : Model) : Yes (asgn r) (seeds 4969) :=
  moveClause r 4969 (sparseMask 0x620c31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1562 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4973 (r : Model) : Yes (asgn r) (seeds 4973) :=
  moveClause r 4973 (sparseMask 0x4e0c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1563 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4974 (r : Model) : Yes (asgn r) (seeds 4974) :=
  moveClause r 4974 (sparseMask 0x1620c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1563 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed4975 (r : Model) : Yes (asgn r) (seeds 4975) :=
  moveClause r 4975 (sparseMask 0x1790c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1564 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed4976 (r : Model) : Yes (asgn r) (seeds 4976) :=
  moveClause r 4976 (sparseMask 0x580c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1564 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4977 (r : Model) : Yes (asgn r) (seeds 4977) :=
  moveClause r 4977 (sparseMask 0x1660c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1564 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed4978 (r : Model) : Yes (asgn r) (seeds 4978) :=
  moveClause r 4978 (sparseMask 0x17d0c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1565 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed4979 (r : Model) : Yes (asgn r) (seeds 4979) :=
  moveClause r 4979 (sparseMask 0x620c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1565 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4980 (r : Model) : Yes (asgn r) (seeds 4980) :=
  moveClause r 4980 (sparseMask 0x16a0c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1565 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed4983 (r : Model) : Yes (asgn r) (seeds 4983) :=
  moveClause r 4983 (sparseMask 0x45019107b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 7 8 h0 h1 h2

theorem seed4985 (r : Model) : Yes (asgn r) (seeds 4985) :=
  moveClause r 4985 (sparseMask 0x1790c39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1566 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed4986 (r : Model) : Yes (asgn r) (seeds 4986) :=
  moveClause r 4986 (sparseMask 0x580c39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1566 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4987 (r : Model) : Yes (asgn r) (seeds 4987) :=
  moveClause r 4987 (sparseMask 0x1a40c39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1566 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4988 (r : Model) : Yes (asgn r) (seeds 4988) :=
  moveClause r 4988 (sparseMask 0x17d0c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1567 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed4989 (r : Model) : Yes (asgn r) (seeds 4989) :=
  moveClause r 4989 (sparseMask 0x620c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1567 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4990 (r : Model) : Yes (asgn r) (seeds 4990) :=
  moveClause r 4990 (sparseMask 0x1a80c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1567 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed4992 (r : Model) : Yes (asgn r) (seeds 4992) :=
  moveClause r 4992 (sparseMask 0x84c0c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1568 r) rfl
  let h1 := pos h (eq1063 r) rfl
  h1 h0.1

theorem seed4993 (r : Model) : Yes (asgn r) (seeds 4993) :=
  moveClause r 4993 (sparseMask 0x8f00c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1568 r) rfl
  let h1 := pos h (eq1145 r) rfl
  h1 h0.2

theorem seed4994 (r : Model) : Yes (asgn r) (seeds 4994) :=
  moveClause r 4994 (sparseMask 0x84b08ef0c3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1568 r) rfl
  let h1 := neg h (eq1063 r) rfl
  let h2 := neg h (eq1145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4997 (r : Model) : Yes (asgn r) (seeds 4997) :=
  moveClause r 4997 (sparseMask 0x17d0c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1569 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed4998 (r : Model) : Yes (asgn r) (seeds 4998) :=
  moveClause r 4998 (sparseMask 0x620c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1569 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4999 (r : Model) : Yes (asgn r) (seeds 4999) :=
  moveClause r 4999 (sparseMask 0x1be0c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1569 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5001 (r : Model) : Yes (asgn r) (seeds 5001) :=
  moveClause r 5001 (sparseMask 0x85609690c42) (by decide +kernel) fun h =>
  let h0 := pos h (eq1570 r) rfl
  let h1 := pos h (eq1068 r) rfl
  let h2 := neg h (eq1206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed5003 (r : Model) : Yes (asgn r) (seeds 5003) :=
  moveClause r 5003 (sparseMask 0x4501c107c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq226 r) rfl
  r.q.triangle 0 7 10 h0 h1 h2

theorem seed5008 (r : Model) : Yes (asgn r) (seeds 5008) :=
  moveClause r 5008 (sparseMask 0x2e0c43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1571 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed5009 (r : Model) : Yes (asgn r) (seeds 5009) :=
  moveClause r 5009 (sparseMask 0x380c45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1572 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed5010 (r : Model) : Yes (asgn r) (seeds 5010) :=
  moveClause r 5010 (sparseMask 0x420c47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1573 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed5011 (r : Model) : Yes (asgn r) (seeds 5011) :=
  moveClause r 5011 (sparseMask 0x1990c49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1574 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5012 (r : Model) : Yes (asgn r) (seeds 5012) :=
  moveClause r 5012 (sparseMask 0x560c49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1574 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed5013 (r : Model) : Yes (asgn r) (seeds 5013) :=
  moveClause r 5013 (sparseMask 0x580c49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1574 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed5014 (r : Model) : Yes (asgn r) (seeds 5014) :=
  moveClause r 5014 (sparseMask 0x19d0c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1575 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5015 (r : Model) : Yes (asgn r) (seeds 5015) :=
  moveClause r 5015 (sparseMask 0x600c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1575 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed5016 (r : Model) : Yes (asgn r) (seeds 5016) :=
  moveClause r 5016 (sparseMask 0x620c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1575 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed5018 (r : Model) : Yes (asgn r) (seeds 5018) :=
  moveClause r 5018 (sparseMask 0x1910c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1576 r) rfl
  let h1 := neg h (eq202 r) rfl
  h0.1 h1

theorem seed5019 (r : Model) : Yes (asgn r) (seeds 5019) :=
  moveClause r 5019 (sparseMask 0x4e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1576 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed5020 (r : Model) : Yes (asgn r) (seeds 5020) :=
  moveClause r 5020 (sparseMask 0x4d01920c4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1576 r) rfl
  let h1 := pos h (eq202 r) rfl
  let h2 := neg h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed5022 (r : Model) : Yes (asgn r) (seeds 5022) :=
  moveClause r 5022 (sparseMask 0x4f006f03bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 8 2 h0 h1 h2

theorem seed5024 (r : Model) : Yes (asgn r) (seeds 5024) :=
  moveClause r 5024 (sparseMask 0x300c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1577 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed5025 (r : Model) : Yes (asgn r) (seeds 5025) :=
  moveClause r 5025 (sparseMask 0x8c0c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1577 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5026 (r : Model) : Yes (asgn r) (seeds 5026) :=
  moveClause r 5026 (sparseMask 0x3a0c51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1578 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed5027 (r : Model) : Yes (asgn r) (seeds 5027) :=
  moveClause r 5027 (sparseMask 0x900c51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1578 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5028 (r : Model) : Yes (asgn r) (seeds 5028) :=
  moveClause r 5028 (sparseMask 0x440c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1579 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5029 (r : Model) : Yes (asgn r) (seeds 5029) :=
  moveClause r 5029 (sparseMask 0x940c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1579 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5030 (r : Model) : Yes (asgn r) (seeds 5030) :=
  moveClause r 5030 (sparseMask 0x1990c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1580 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5031 (r : Model) : Yes (asgn r) (seeds 5031) :=
  moveClause r 5031 (sparseMask 0x9c0c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1580 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5032 (r : Model) : Yes (asgn r) (seeds 5032) :=
  moveClause r 5032 (sparseMask 0x19d0c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1581 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5033 (r : Model) : Yes (asgn r) (seeds 5033) :=
  moveClause r 5033 (sparseMask 0x620c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1581 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5034 (r : Model) : Yes (asgn r) (seeds 5034) :=
  moveClause r 5034 (sparseMask 0xa00c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1581 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5037 (r : Model) : Yes (asgn r) (seeds 5037) :=
  moveClause r 5037 (sparseMask 0x4f00a904c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 8 3 h0 h1 h2

theorem seed5039 (r : Model) : Yes (asgn r) (seeds 5039) :=
  moveClause r 5039 (sparseMask 0x1230c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1582 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

end ElevenFiveSAT
