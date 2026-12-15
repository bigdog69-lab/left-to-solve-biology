import HHEncloseDigits

/-!
# Scalar convolution from packed natural multiplication

Bounds apply only to input digits. At most 1024 products are added at
a given degree. The 480-bit output digits accommodate both center parts
and the radius without carry. The final rounding is unchanged.
-/
namespace HHQ.Pack
variable {x y : Pack} {f g : ℕ → B} {n k p : ℕ}

private def cp (f : ℕ → B) (i : ℕ) := (f i).c.toNat
private def cn (f : ℕ → B) (i : ℕ) := (-(f i).c).toNat
private def rd (f : ℕ → B) (i : ℕ) := (f i).r.toNat
private def mag (f : ℕ → B) (i : ℕ) := cp f i + cn f i
private def sz (f : ℕ → B) (i : ℕ) := mag f i + rd f i

private theorem sz_max (hx : x.Is f n) (i : ℕ) (hi : i < n) : sz f i ≤ 3*bound := by
  obtain ⟨hp,hn,hr,ap,an,ar⟩ := hx i hi
  unfold sz mag cp cn rd
  omega

private def limit : ℕ := 1024 * ((3*bound)*(3*bound))

private theorem small : limit + limit < base := by
  unfold limit bound base
  decide +kernel

private theorem diag_le {u v : ℕ → ℕ} (hk : k < n) (h : k < 1024)
    (hu : ∀ i < n, u i ≤ 3*bound) (hv : ∀ i < n, v i ≤ 3*bound) :
    diag u v k ≤ limit := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (k+1), (3*bound)*(3*bound) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      exact Nat.mul_le_mul (hu _ (by omega)) (hv _ (by omega))
    _ = (k+1)*((3*bound)*(3*bound)) := by simp
    _ ≤ limit := Nat.mul_le_mul_right _ h

private theorem cp_rep (h : x.Is f n) : Rep x.pos (cp f) n :=
  (rep_digit x.pos n).congr fun i hi => (h i hi).1

private theorem cn_rep (h : x.Is f n) : Rep x.neg (cn f) n :=
  (rep_digit x.neg n).congr fun i hi => (h i hi).2.1

private theorem rd_rep (h : x.Is f n) : Rep x.rad (rd f) n :=
  (rep_digit x.rad n).congr fun i hi => by
    rw [rd,←(h i hi).2.2.1,Int.toNat_natCast]

private theorem extract {x : ℕ} {a b c d : ℕ → ℕ}
    (h : Rep x (fun j => diag a b j + diag c d j) n)
    (hk : k < n) (hlim : k < 1024)
    (ha : ∀ i < n, a i ≤ 3*bound) (hb : ∀ i < n, b i ≤ 3*bound)
    (hc : ∀ i < n, c i ≤ 3*bound) (hd : ∀ i < n, d i ≤ 3*bound) :
    digit x k = diag a b k + diag c d k := by
  apply h.get hk
  intro i hi
  exact lt_of_le_of_lt (Nat.add_le_add (diag_le (hi.trans_lt hk) (hi.trans_lt hlim) ha hb)
    (diag_le (hi.trans_lt hk) (hi.trans_lt hlim) hc hd)) small

private theorem center_eq (f : ℕ → B) (i : ℕ) :
    (cp f i : ℤ) - (cn f i : ℤ) = (f i).c := by
  unfold cp cn
  omega

private theorem mag_eq (f : ℕ → B) (i : ℕ) : (mag f i : ℤ) = |(f i).c| := by
  unfold mag cp cn
  rw [abs_eq_max_neg]
  omega

private theorem rd_eq (h : x.Is f n) (i : ℕ) (hi : i < n) :
    (rd f i : ℤ) = (f i).r := by
  rw [rd,←(h i hi).2.2.1,Int.toNat_natCast]

private theorem sz_eq (h : x.Is f n) (i : ℕ) (hi : i < n) :
    (sz f i : ℤ) = (f i).mag := by
  rw [sz,Nat.cast_add,mag_eq,rd_eq h i hi,B.mag]

private theorem accum_c (f : ℕ → B) (n : ℕ) :
    (B.accum f n).c = ∑ i ∈ Finset.range n, (f i).c := by
  induction n with
  | zero => simp [B.accum,B.zero]
  | succ n ih => simp only [B.accum,B.add,Finset.sum_range_succ,ih]

private theorem accum_r (f : ℕ → B) (n : ℕ) :
    (B.accum f n).r = ∑ i ∈ Finset.range n, (f i).r := by
  induction n with
  | zero => simp [B.accum,B.zero]
  | succ n ih => simp only [B.accum,B.add,Finset.sum_range_succ,ih]

private theorem raw_spec (hx : x.Is f n) (hy : y.Is g n) (hk : k < n) (hlim : k < 1024) :
    (raw x y).atB k = B.accum (fun i => (f i).raw (g (k-i))) (k+1) ∧
    digit (raw x y).pos k < 2^475 ∧ digit (raw x y).neg k < 2^475 ∧
    digit (raw x y).rad k < 2^475 := by
  have xp := cp_rep hx
  have xn := cn_rep hx
  have xr := rd_rep hx
  have yp := cp_rep hy
  have yn := cn_rep hy
  have yr := rd_rep hy
  have ap (i : ℕ) (hi : i < n) : cp f i ≤ 3*bound := by
    have := sz_max hx i hi
    unfold sz mag at this
    omega
  have an (i : ℕ) (hi : i < n) : cn f i ≤ 3*bound := by
    have := sz_max hx i hi
    unfold sz mag at this
    omega
  have ar (i : ℕ) (hi : i < n) : rd f i ≤ 3*bound := by
    have := sz_max hx i hi
    unfold sz at this
    omega
  have am (i : ℕ) (hi : i < n) : mag f i ≤ 3*bound := by
    have := sz_max hx i hi
    unfold sz at this
    omega
  have bp (i : ℕ) (hi : i < n) : cp g i ≤ 3*bound := by
    have := sz_max hy i hi
    unfold sz mag at this
    omega
  have bn (i : ℕ) (hi : i < n) : cn g i ≤ 3*bound := by
    have := sz_max hy i hi
    unfold sz mag at this
    omega
  have br (i : ℕ) (hi : i < n) : rd g i ≤ 3*bound := by
    have := sz_max hy i hi
    unfold sz at this
    omega
  have pos := extract ((xp.mul yp).add (xn.mul yn)) hk hlim ap bp an bn
  have neg := extract ((xp.mul yn).add (xn.mul yp)) hk hlim ap bn an bp
  have rad := extract (a:=mag f) (d:=sz g) (((xp.add xn).mul yr).add
    (xr.mul ((yp.add yn).add yr))) hk hlim am br ar (sz_max hy)
  constructor
  case right =>
    have b : limit + limit < 2^475 := by unfold limit bound; decide +kernel
    rw [raw]
    dsimp only
    rw [pos,neg,rad]
    exact ⟨(Nat.add_le_add (diag_le hk hlim ap bp) (diag_le hk hlim an bn)).trans_lt b,
      (Nat.add_le_add (diag_le hk hlim ap bn) (diag_le hk hlim an bp)).trans_lt b,
      (Nat.add_le_add (diag_le hk hlim am br) (diag_le hk hlim ar (sz_max hy))).trans_lt b⟩
  rw [atB,raw]
  dsimp only
  rw [pos,neg,rad]
  suffices ((↑(diag (cp f) (cp g) k + diag (cn f) (cn g) k) : ℤ) -
      ↑(diag (cp f) (cn g) k + diag (cn f) (cp g) k) =
      (B.accum (fun i => (f i).raw (g (k-i))) (k+1)).c) ∧
      ((↑(diag (mag f) (rd g) k + diag (rd f) (sz g) k) : ℤ) =
      (B.accum (fun i => (f i).raw (g (k-i))) (k+1)).r) by rw [this.1,this.2]
  constructor
  · simp only [accum_c,B.raw,diag,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←center_eq f i,←center_eq g (k-i)]
    ring
  · simp only [accum_r,B.raw,diag,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [mag_eq,rd_eq hy _ (by omega),rd_eq hx _ (by omega),sz_eq hy _ (by omega)]

theorem raw_eq (hx : x.Is f n) (hy : y.Is g n) (hk : k < n) (hlim : k < 1024) :
    (raw x y).atB k = B.accum (fun i => (f i).raw (g (k-i))) (k+1) :=
  (raw_spec hx hy hk hlim).1

theorem raw_small (hx : x.Is f n) (hy : y.Is g n) (hk : k < n) (hlim : k < 1024) :
    digit (raw x y).pos k < 2^475 ∧ digit (raw x y).neg k < 2^475 ∧
    digit (raw x y).rad k < 2^475 :=
  (raw_spec hx hy hk hlim).2

theorem conv_eq (hx : x.Is f n) (hy : y.Is g n) (hk : k < n) (hlim : k < 1024) :
    conv p k x y = B.conv p k f g := by
  rw [conv,raw_eq hx hy hk hlim]
  rfl

#print axioms conv_eq
end HHQ.Pack
