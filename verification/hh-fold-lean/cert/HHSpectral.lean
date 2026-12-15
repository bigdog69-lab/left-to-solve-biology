import HHNewton

/-!
The 3×3 return-map spectrum and directional tests at the candidate fold.
Matrix and derivative enclosures include an extra 2⁻³⁴ on both sides
to permit direct per-arc interval propagation. Tangent bounds are unchanged.
The numerical input consists of dyadic enclosures for the matrix, tangent,
and derivative vectors. This path bypasses the interval linear solve for
the left vector and the Liouville determinant estimate. It only uses the
cross product of the first two columns of M−I and the principal minors.
-/
namespace HHSpectrum

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Fin 3 → Vec
noncomputable def dot (l v : Vec) : ℝ :=
  l 0 * v 0 + l 1 * v 1 + l 2 * v 2
noncomputable def cross (M : Mat) : Vec :=
  ![M 1 0*M 2 1 - M 2 0*(M 1 1-1),
    M 2 0*M 0 1 - (M 0 0-1)*M 2 1,
    (M 0 0-1)*(M 1 1-1) - M 1 0*M 0 1]
noncomputable def trace (M : Mat) : ℝ := M 0 0 + M 1 1 + M 2 2
noncomputable def minorSum (M : Mat) : ℝ :=
  M 0 0*M 1 1 - M 0 1*M 1 0 + (M 0 0*M 2 2 - M 0 2*M 2 0) +
  (M 1 1*M 2 2 - M 1 2*M 2 1)

def Box (x a b : ℝ) : Prop := a ≤ x ∧ x ≤ b

private theorem left_box {x a b y p q : ℝ} (h : Box x a b)
    (ha : Box (a*y) p q) (hb : Box (b*y) p q) : Box (x*y) p q := by
  rcases le_total 0 y with h0|h0
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right h.1 h0),
      (mul_le_mul_of_nonneg_right h.2 h0).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right h.2 h0),
      (mul_le_mul_of_nonpos_right h.1 h0).trans ha.2⟩

private theorem mul_box {x a b y c d : ℝ} (hx : Box x a b) (hy : Box y c d)
    (p q : ℝ)
    (corners : Box (a*c) p q ∧ Box (a*d) p q ∧ Box (b*c) p q ∧ Box (b*d) p q) :
    Box (x*y) p q := by
  rw [mul_comm]
  apply left_box hy
  · rw [mul_comm]
    exact left_box hx corners.1 corners.2.2.1
  · rw [mul_comm]
    exact left_box hx corners.2.1 corners.2.2.2

private theorem sub_box {x a b y c d : ℝ} (hx : Box x a b) (hy : Box y c d) :
    Box (x-y) (a-d) (b-c) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem add_box {x a b y c d : ℝ} (hx : Box x a b) (hy : Box y c d) :
    Box (x+y) (a+c) (b+d) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem sign_pos {x a b : ℝ} (h : Box x a b) (h0 : 0 < a) : 0 < x :=
  h0.trans_le h.1

private theorem sign_neg {x a b : ℝ} (h : Box x a b) (h0 : b < 0) : x < 0 :=
  h.2.trans_lt h0

private theorem tight {x a b : ℝ} (h : Box x a b) (h0 : -(1/10:ℝ) < a ∧ b < 1/10) :
    |x| < 1/10 := abs_lt.mpr ⟨h0.1.trans_le h.1,h.2.trans_lt h0.2⟩

structure Enclosed (M : Mat) (v w q : Vec) : Prop where
  m00 : Box (M 0 0) (-33121665652275729266705891650632691595/2^128) (-33121665612661640593333943501317518807/2^128)
  m01 : Box (M 0 1) (-54940125679096516574635573688600585625/2^128) (-54940125639482431121525284270287821555/2^128)
  m02 : Box (M 0 2) (-168171391247562302246364914127247929780/2^128) (-168171391207948215178771184607301508254/2^128)
  m10 : Box (M 1 0) (-46377274225466986588896602991658403369/2^128) (-46377274185852894847018720598245067851/2^128)
  m11 : Box (M 1 1) (-76927691423708587612299157505216807047/2^128) (-76927691384094500422574377234142133521/2^128)
  m12 : Box (M 1 2) (-235475196558559028173568285461327987971/2^128) (-235475196518944938701560675941657900777/2^128)
  m20 : Box (M 2 0) (88693663484694632440857140952459746543/2^128) (88693663524308733308314591838697030151/2^128)
  m21 : Box (M 2 1) (147119443557705709165032745861700624270/2^128) (147119443597319801513404772186222230924/2^128)
  m22 : Box (M 2 2) (450331723939958891093875071680948553571/2^128) (450331723979572987702122924960570769105/2^128)
  v0 : Box (v 0) (-127074678533318165215588770488943246259/2^128) (-127074678533318165215588770351504292785/2^128)
  v1 : Box (v 1) (-177931184872452783339005908705008872581/2^128) (-177931184872452783339005908567569919107/2^128)
  v2 : Box (v 2) (340282366920938463463374607431768211456/2^128) (340282366920938463463374607431768211456/2^128)
  w0 : Box (w 0) (10958558183559845202195793051615741291664/2^128) (10958558183599459427147994691729420632176/2^128)
  w1 : Box (w 1) (14778045671452835335164871980388877273745/2^128) (14778045671492449605093756819597922121039/2^128)
  w2 : Box (w 2) (-27426166779963305590612807759885328305266/2^128) (-27426166779923691140248267328390668647692/2^128)
  q0 : Box (q 0) (-54856478216308522230174592383160068908/2^128) (-54856478176694437662328076151589716234/2^128)
  q1 : Box (q 1) (-77202076465163261825036934441861672493/2^128) (-77202076425549175883241607139002738779/2^128)
  q2 : Box (q 2) (143759054529636703612578306865118714558/2^128) (143759054569250793610112866346137738924/2^128)

set_option maxHeartbeats 3200000 in
theorem signs (M : Mat) (v w q : Vec) (h : Enclosed M v w q) :
    0 < dot (cross M) v ∧ dot (cross M) w < 0 ∧ 0 < dot (cross M) q ∧
    |trace M - 1| + |minorSum M - (trace M - 1)| < 1 := by
  have one : Box 1 1 1 := ⟨le_rfl,le_rfl⟩
  have m0 := sub_box h.m00 one
  have m1 := sub_box h.m11 one
  have l0p := mul_box h.m10 h.m21 (-5892456751193/10^14) (-5892456744572/10^14) (by norm_num [Box])
  have l0n := mul_box h.m20 m1 (-31957181857163/10^14) (-31957181839855/10^14) (by norm_num [Box])
  have l0 := sub_box l0p l0n
  have l1p := mul_box h.m20 h.m01 (-4208267639924/10^14) (-4208267635009/10^14) (by norm_num [Box])
  have l1n := mul_box m0 h.m21 (-47442786351819/10^14) (-47442786334010/10^14) (by norm_num [Box])
  have l1 := sub_box l1p l1n
  have l2p := mul_box m0 m1 (134541072029013/10^14) (134541072056062/10^14) (by norm_num [Box])
  have l2n := mul_box h.m10 h.m01 (2200472663866/10^14) (2200472667334/10^14) (by norm_num [Box])
  have l2 := sub_box l2p l2n
  have pv0 := mul_box l0 h.v0 (-9733582714592/10^14) (-9733582705655/10^14) (by norm_num [Box])
  have pv1 := mul_box l1 h.v1 (-22607016673479/10^14) (-22607016661595/10^14) (by norm_num [Box])
  have pv2 := mul_box l2 h.v2 (132340599361679/10^14) (132340599392196/10^14) (by norm_num [Box])
  have sv01 := add_box pv0 pv1
  have sv := add_box sv01 pv2
  have pw0 := mul_box l0 h.w0 (839396437162312/10^14) (839396437935964/10^14) (by norm_num [Box])
  have pw1 := mul_box l1 h.w1 (1877622098452524/10^14) (1877622099444433/10^14) (by norm_num [Box])
  have pw2 := mul_box l2 h.w2 (-10666422076269329/10^14) (-10666422073794304/10^14) (by norm_num [Box])
  have sw01 := add_box pw0 pw1
  have sw := add_box sw01 pw2
  have pq0 := mul_box l0 h.q0 (-4201860467502/10^14) (-4201860460609/10^14) (by norm_num [Box])
  have pq1 := mul_box l1 h.q1 (-9808896799773/10^14) (-9808896789583/10^14) (by norm_num [Box])
  have pq2 := mul_box l2 h.q2 (55909918613387/10^14) (55909918641687/10^14) (by norm_num [Box])
  have sq01 := add_box pq0 pq1
  have sq := add_box sq01 pq2
  have c01p := mul_box h.m00 h.m11 (2200472663685/10^14) (2200472667451/10^14) (by norm_num [Box])
  have c01n := mul_box h.m01 h.m10 (2200472663866/10^14) (2200472667334/10^14) (by norm_num [Box])
  have c01 := sub_box c01p c01n
  have c02p := mul_box h.m00 h.m22 (-12881481707870/10^14) (-12881481691329/10^14) (by norm_num [Box])
  have c02n := mul_box h.m02 h.m20 (-12881481703950/10^14) (-12881481695162/10^14) (by norm_num [Box])
  have c02 := sub_box c02p c02n
  have c12p := mul_box h.m11 h.m22 (-29918261367240/10^14) (-29918261349201/10^14) (by norm_num [Box])
  have c12n := mul_box h.m12 h.m21 (-29918261365562/10^14) (-29918261352472/10^14) (by norm_num [Box])
  have c12 := sub_box c12p c12n
  have part := add_box c01 c02
  have minor := add_box part c12
  have tr01 := add_box h.m00 h.m11
  have tr := add_box tr01 h.m22
  have trace1 := sub_box tr one
  have det := sub_box minor trace1
  have ht : |trace M - 1| < 1/10 := tight trace1 (by norm_num)
  have hd : |minorSum M - (trace M - 1)| < 1/10 := tight det (by norm_num)
  exact ⟨sign_pos sv (by norm_num),sign_neg sw (by norm_num),sign_pos sq (by norm_num),
    (add_lt_add ht hd).trans (by norm_num)⟩

end HHSpectrum
