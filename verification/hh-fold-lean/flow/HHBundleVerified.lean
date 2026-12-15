import HHBundleFinal
import HHBundleVP128B0
import HHBundleVP128B1
import HHBundleVP128B2
import HHBundleVP128B3
import HHBundleVP128B4
import HHBundleVP128B5
import HHBundleVP128B6
import HHBundleVP128B7
import HHBundleVP128B8
import HHBundleVP128B9
import HHBundleVP128B10
import HHBundleVP128B11
import HHBundleVP128B12
import HHBundleVP128B13
import HHBundleVP128B14
import HHBundleVP128B15
import HHBundleVP128B16
import HHBundleVP128B17
import HHBundleVP128B18
import HHBundleVP128B19
import HHBundleVP128B20
import HHBundleVP128B21
import HHBundleVP128B22
import HHBundleVP128B23
import HHBundleVP128B24
import HHBundleVP128B25
import HHBundleVP128B26
import HHBundleVP128B27
import HHBundleVP128B28
import HHBundleVP128B29
import HHBundleVP128B30
import HHBundleVP128B31
import HHBundleVP128B32
import HHBundleVP128B33
import HHBundleVP128B34
import HHBundleVP128B35
import HHBundleVP128B36
import HHBundleVP128B37
import HHBundleVP128B38
import HHBundleVP128B39
import HHBundleVP128B40
import HHBundleVP128B41
import HHBundleVP128B42
import HHBundleVP128B43
import HHBundleVP128B44
import HHBundleVP128B45
import HHBundleVP128B46
import HHBundleVP128B47
import HHBundleVP192B0
import HHBundleVP192B1
import HHBundleVP192B2
import HHBundleVP192B3
import HHBundleVP192B4
import HHBundleVP192B5
import HHBundleVP192B6
import HHBundleVP192B7
import HHBundleVP192B8
import HHBundleVP192B9
import HHBundleVP192B10
import HHBundleVP192B11
import HHBundleVP192B12
import HHBundleVP192B13
import HHBundleVP192B14
import HHBundleVP192B15
import HHBundleVP192B16
import HHBundleVP192B17
import HHBundleVP192B18
import HHBundleVP192B19
import HHBundleVP192B20
import HHBundleVP192B21
import HHBundleVP192B22
import HHBundleVP192B23

namespace HHBundle

theorem pass128 : ∀ u, u < 48 → ∀ i : Fin 12,
    checkList 128 ((u*12 + i.val) % 48) (blocks128 u i.val) = true
  | 0,_ => passP128B0
  | 1,_ => passP128B1
  | 2,_ => passP128B2
  | 3,_ => passP128B3
  | 4,_ => passP128B4
  | 5,_ => passP128B5
  | 6,_ => passP128B6
  | 7,_ => passP128B7
  | 8,_ => passP128B8
  | 9,_ => passP128B9
  | 10,_ => passP128B10
  | 11,_ => passP128B11
  | 12,_ => passP128B12
  | 13,_ => passP128B13
  | 14,_ => passP128B14
  | 15,_ => passP128B15
  | 16,_ => passP128B16
  | 17,_ => passP128B17
  | 18,_ => passP128B18
  | 19,_ => passP128B19
  | 20,_ => passP128B20
  | 21,_ => passP128B21
  | 22,_ => passP128B22
  | 23,_ => passP128B23
  | 24,_ => passP128B24
  | 25,_ => passP128B25
  | 26,_ => passP128B26
  | 27,_ => passP128B27
  | 28,_ => passP128B28
  | 29,_ => passP128B29
  | 30,_ => passP128B30
  | 31,_ => passP128B31
  | 32,_ => passP128B32
  | 33,_ => passP128B33
  | 34,_ => passP128B34
  | 35,_ => passP128B35
  | 36,_ => passP128B36
  | 37,_ => passP128B37
  | 38,_ => passP128B38
  | 39,_ => passP128B39
  | 40,_ => passP128B40
  | 41,_ => passP128B41
  | 42,_ => passP128B42
  | 43,_ => passP128B43
  | 44,_ => passP128B44
  | 45,_ => passP128B45
  | 46,_ => passP128B46
  | 47,_ => passP128B47
  | _+48,h => by omega

theorem pass192 : ∀ u, u < 24 → ∀ i : Fin 4,
    checkList 192 ((u*4 + i.val) % 48) (blocks192 u i.val) = true
  | 0,_ => passP192B0
  | 1,_ => passP192B1
  | 2,_ => passP192B2
  | 3,_ => passP192B3
  | 4,_ => passP192B4
  | 5,_ => passP192B5
  | 6,_ => passP192B6
  | 7,_ => passP192B7
  | 8,_ => passP192B8
  | 9,_ => passP192B9
  | 10,_ => passP192B10
  | 11,_ => passP192B11
  | 12,_ => passP192B12
  | 13,_ => passP192B13
  | 14,_ => passP192B14
  | 15,_ => passP192B15
  | 16,_ => passP192B16
  | 17,_ => passP192B17
  | 18,_ => passP192B18
  | 19,_ => passP192B19
  | 20,_ => passP192B20
  | 21,_ => passP192B21
  | 22,_ => passP192B22
  | 23,_ => passP192B23
  | _+24,h => by omega

theorem checked (P k c : ℕ) (hP : P = 128 ∨ P = 192)
    (hk : k < 48) (hc : c < columns P) : checkList P k (data P k c) = true := by
  rcases hP with rfl|rfl
  · change c < 12 at hc
    have h := pass128 ((c*48+k)/12) (by omega) ⟨(c*48+k)%12,by omega⟩
    have eq : (((c*48+k)/12)*12+(c*48+k)%12)%48=k := by omega
    simp only [eq] at h
    exact h
  · change c < 2 at hc
    have h := pass192 ((c*48+k)/4) (by omega) ⟨(c*48+k)%4,by omega⟩
    have eq : (((c*48+k)/4)*4+(c*48+k)%4)%48=k := by omega
    simp only [eq] at h
    exact h

#print axioms HHBundle.checked
end HHBundle
