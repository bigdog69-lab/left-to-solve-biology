import HHEncloseScaleDefs

/-! Directed division can be checked with two integer inequalities per
component. The zero flag removes the radius surcharge on exact zeros. -/
namespace HHQ.Pack

theorem scaled_exact {xp xn xr yp yn yr s d z : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hz : z = if xp = xn ∧ xr = 0 then 0 else 1)
    (h1 : xn*s + yp*d ≤ xp*s + yn*d) (h2 : xp*s + yn*d + 1 ≤ xn*s + yp*d + d)
    (h3 : yr*d ≤ xr*s + z*(2*d)) (h4 : xr*s + z*(2*d) + 1 ≤ yr*d + d) :
    (B.mk ((xp:ℤ)-xn) xr).scale s d = B.mk ((yp:ℤ)-yn) yr := by
  have sd : (0:ℤ) < d := by exact_mod_cast hd
  have nz : (s:ℤ) ≠ 0 := by omega
  have a : (xn:ℤ)*s + yp*d ≤ (xp:ℤ)*s + yn*d := by exact_mod_cast h1
  have b : (xp:ℤ)*s + yn*d + 1 ≤ (xn:ℤ)*s + yp*d + d := by exact_mod_cast h2
  have c : (yr:ℤ)*d ≤ (xr:ℤ)*s + z*(2*(d:ℤ)) := by exact_mod_cast h3
  have e : (xr:ℤ)*s + z*(2*(d:ℤ)) + 1 ≤ (yr:ℤ)*d + d := by exact_mod_cast h4
  have pc : ((xp:ℤ)-xn)*s/d = (yp:ℤ)-yn := by
    rw [Int.ediv_eq_iff_of_pos sd]
    constructor <;> linarith only [a,b]
  have pr : (xr:ℤ)*s/d = (yr:ℤ)-(z:ℤ)*2 := by
    rw [Int.ediv_eq_iff_of_pos sd]
    constructor <;> linarith only [c,e]
  simp only [B.scale,B.reduce,abs_of_nonneg (Int.natCast_nonneg s),Bool.and_eq_true,beq_iff_eq,
    mul_eq_zero,nz,or_false,sub_eq_zero,Int.ofNat_inj,Int.natCast_eq_zero,add_zero]
  split
  · rename_i he
    rw [if_pos he] at hz
    rw [hz,he.2] at pr
    rw [he.1] at pc
    simp only [sub_self,zero_mul,Int.natCast_zero,Int.zero_ediv,sub_zero] at pc pr
    exact congrArg₂ B.mk pc pr
  · rename_i he
    rw [if_neg he] at hz
    rw [pc,pr,hz]
    simp

end HHQ.Pack
