import HHBundle

/-! A stored endpoint code is exactly the next packet's initial interval. -/
namespace HHBundle
open HHMesh

private theorem low_bits (x a b c : ℕ) (h : b+c ≤ a) :
    ((x % 2^a) >>> b) % 2^c = (x >>> b) % 2^c := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have r : 2^a = (2:ℕ)^b * 2^(a-b) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [r,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))

private def bands (P x n : ℕ) : Band :=
  let q := x >>> n
  ⟨((q % 2^(P+16) : ℕ):ℤ) - 2^(P+15),
   (((q >>> (P+16)) % 2^(P+16) : ℕ):ℤ) - 2^(P+15)⟩

private theorem bands_eq (P x n : ℕ) (h : n+(P+16)+(P+16) ≤ 8*(P+16)) :
    bands P (x % 2^(8*(P+16))) n = bands P x n := by
  unfold bands
  dsimp only
  rw [← Nat.shiftRight_add,← Nat.shiftRight_add,low_bits _ _ _ _ h,
    low_bits _ _ _ _ (by omega)]

private theorem as_bands (P x : ℕ) :
    unpack P x = ⟨0,bands P x 0,bands P x (2*(P+16)),bands P x (4*(P+16)),
      bands P x (6*(P+16))⟩ := by
  have h : x >>> 0 = x := by simp
  unfold bands
  dsimp only
  rw [h]
  rfl

theorem raw_link {P : ℕ} {a b : Raw} (h : a.out = code P b) :
    a.finish P = b.start P := by
  rw [Raw.finish, Raw.start,h,code,as_bands,as_bands]
  rw [bands_eq _ _ 0 (by omega),bands_eq _ _ (2*(P+16)) (by omega),
    bands_eq _ _ (4*(P+16)) (by omega),bands_eq _ _ (6*(P+16)) (by omega)]

#print axioms HHBundle.raw_link
end HHBundle
