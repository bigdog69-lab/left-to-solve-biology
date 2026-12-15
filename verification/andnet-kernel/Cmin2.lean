import Tmin20
import Tmin21
import Tmin22
namespace Five.min2
set_option maxHeartbeats 0
theorem all : Span true db 1 4969 :=
  (fuse Tmin20 (fuse Tmin21 Tmin22))
theorem impossible (t : Table) (g : GoodNet 5 t) (h : Branch true t) : False :=
  contradiction (k := 4968) all (by decide +kernel) (by decide +kernel) t g h
end Five.min2
