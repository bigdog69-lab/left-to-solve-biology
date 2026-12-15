import HHBundle
import HHBundleDP128B0
import HHBundleDP128B1
import HHBundleDP128B2
import HHBundleDP128B3
import HHBundleDP128B4
import HHBundleDP128B5
import HHBundleDP128B6
import HHBundleDP128B7
import HHBundleDP128B8
import HHBundleDP128B9
import HHBundleDP128B10
import HHBundleDP128B11
import HHBundleDP128B12
import HHBundleDP128B13
import HHBundleDP128B14
import HHBundleDP128B15
import HHBundleDP128B16
import HHBundleDP128B17
import HHBundleDP128B18
import HHBundleDP128B19
import HHBundleDP128B20
import HHBundleDP128B21
import HHBundleDP128B22
import HHBundleDP128B23
import HHBundleDP128B24
import HHBundleDP128B25
import HHBundleDP128B26
import HHBundleDP128B27
import HHBundleDP128B28
import HHBundleDP128B29
import HHBundleDP128B30
import HHBundleDP128B31
import HHBundleDP128B32
import HHBundleDP128B33
import HHBundleDP128B34
import HHBundleDP128B35
import HHBundleDP128B36
import HHBundleDP128B37
import HHBundleDP128B38
import HHBundleDP128B39
import HHBundleDP128B40
import HHBundleDP128B41
import HHBundleDP128B42
import HHBundleDP128B43
import HHBundleDP128B44
import HHBundleDP128B45
import HHBundleDP128B46
import HHBundleDP128B47
import HHBundleDP192B0
import HHBundleDP192B1
import HHBundleDP192B2
import HHBundleDP192B3
import HHBundleDP192B4
import HHBundleDP192B5
import HHBundleDP192B6
import HHBundleDP192B7
import HHBundleDP192B8
import HHBundleDP192B9
import HHBundleDP192B10
import HHBundleDP192B11
import HHBundleDP192B12
import HHBundleDP192B13
import HHBundleDP192B14
import HHBundleDP192B15
import HHBundleDP192B16
import HHBundleDP192B17
import HHBundleDP192B18
import HHBundleDP192B19
import HHBundleDP192B20
import HHBundleDP192B21
import HHBundleDP192B22
import HHBundleDP192B23

namespace HHBundle

def blocks128 : ℕ → ℕ → List Raw
  | 0 => blockP128B0
  | 1 => blockP128B1
  | 2 => blockP128B2
  | 3 => blockP128B3
  | 4 => blockP128B4
  | 5 => blockP128B5
  | 6 => blockP128B6
  | 7 => blockP128B7
  | 8 => blockP128B8
  | 9 => blockP128B9
  | 10 => blockP128B10
  | 11 => blockP128B11
  | 12 => blockP128B12
  | 13 => blockP128B13
  | 14 => blockP128B14
  | 15 => blockP128B15
  | 16 => blockP128B16
  | 17 => blockP128B17
  | 18 => blockP128B18
  | 19 => blockP128B19
  | 20 => blockP128B20
  | 21 => blockP128B21
  | 22 => blockP128B22
  | 23 => blockP128B23
  | 24 => blockP128B24
  | 25 => blockP128B25
  | 26 => blockP128B26
  | 27 => blockP128B27
  | 28 => blockP128B28
  | 29 => blockP128B29
  | 30 => blockP128B30
  | 31 => blockP128B31
  | 32 => blockP128B32
  | 33 => blockP128B33
  | 34 => blockP128B34
  | 35 => blockP128B35
  | 36 => blockP128B36
  | 37 => blockP128B37
  | 38 => blockP128B38
  | 39 => blockP128B39
  | 40 => blockP128B40
  | 41 => blockP128B41
  | 42 => blockP128B42
  | 43 => blockP128B43
  | 44 => blockP128B44
  | 45 => blockP128B45
  | 46 => blockP128B46
  | 47 => blockP128B47
  | _ => fun _ => []

def blocks192 : ℕ → ℕ → List Raw
  | 0 => blockP192B0
  | 1 => blockP192B1
  | 2 => blockP192B2
  | 3 => blockP192B3
  | 4 => blockP192B4
  | 5 => blockP192B5
  | 6 => blockP192B6
  | 7 => blockP192B7
  | 8 => blockP192B8
  | 9 => blockP192B9
  | 10 => blockP192B10
  | 11 => blockP192B11
  | 12 => blockP192B12
  | 13 => blockP192B13
  | 14 => blockP192B14
  | 15 => blockP192B15
  | 16 => blockP192B16
  | 17 => blockP192B17
  | 18 => blockP192B18
  | 19 => blockP192B19
  | 20 => blockP192B20
  | 21 => blockP192B21
  | 22 => blockP192B22
  | 23 => blockP192B23
  | _ => fun _ => []

def data (P k c : ℕ) : List Raw :=
  let i := c*48+k
  if P = 192 then blocks192 (i/4) (i%4) else blocks128 (i/12) (i%12)

def first (P k c : ℕ) : Raw := (data P k c).headD ⟨0,0,0,0⟩
def last (P k c : ℕ) : Raw := (data P k c).getLast?.getD ⟨0,0,0,0⟩

end HHBundle
