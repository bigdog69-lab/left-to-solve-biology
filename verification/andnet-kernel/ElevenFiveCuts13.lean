import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut1_7_z_10s (r : Model) (z : Fin 11) (b0 : q6713 r) : ¬Clash r.a r.g r.d 1 7 z 10 :=
  cut r 1 7 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_7_z_10s (r : Model) (z : Fin 11) (b0 : q6783 r) : ¬Clash r.a r.g r.d 3 7 z 10 :=
  cut r 3 7 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_0_10_us (r : Model) (u : Fin 11) (b0 : q6642 r) : ¬Clash r.a r.g r.d 7 0 10 u :=
  cut r 7 0 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_1_10_us (r : Model) (u : Fin 11) (b0 : q6715 r) : ¬Clash r.a r.g r.d 7 1 10 u :=
  cut r 7 1 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_3_10_us (r : Model) (u : Fin 11) (b0 : q6784 r) : ¬Clash r.a r.g r.d 7 3 10 u :=
  cut r 7 3 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_10_z_us (r : Model) (z : Fin 11) (u : Fin 11) (b0 : q1256 r) : ¬Clash r.a r.g r.d 7 10 z u :=
  cut r 7 10 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_9_z_10s (r : Model) (z : Fin 11) (b0 : q6786 r) : ¬Clash r.a r.g r.d 3 9 z 10 :=
  cut r 3 9 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_z_5s (r : Model) (z : Fin 11) (b0 : q6554 r) : ¬Clash r.a r.g r.d 4 2 z 5 :=
  cut r 4 2 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_5_us (r : Model) (u : Fin 11) (b0 : q6552 r) : ¬Clash r.a r.g r.d 2 4 5 u :=
  cut r 2 4 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_6s (r : Model) (z : Fin 11) (b0 : q6587 r) : ¬Clash r.a r.g r.d 4 2 z 6 :=
  cut r 4 2 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_6_us (r : Model) (u : Fin 11) (b0 : q6585 r) : ¬Clash r.a r.g r.d 2 4 6 u :=
  cut r 2 4 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_6s (r : Model) (z : Fin 11) (b0 : q6507 r) : ¬Clash r.a r.g r.d 0 3 z 6 :=
  cut r 0 3 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_6s (r : Model) (z : Fin 11) (b0 : q6580 r) : ¬Clash r.a r.g r.d 1 3 z 6 :=
  cut r 1 3 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_6s (r : Model) (z : Fin 11) (b0 : q6733 r) : ¬Clash r.a r.g r.d 4 3 z 6 :=
  cut r 4 3 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_6_us (r : Model) (u : Fin 11) (b0 : q6510 r) : ¬Clash r.a r.g r.d 3 0 6 u :=
  cut r 3 0 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_6_us (r : Model) (u : Fin 11) (b0 : q6582 r) : ¬Clash r.a r.g r.d 3 1 6 u :=
  cut r 3 1 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_6_us (r : Model) (u : Fin 11) (b0 : q6732 r) : ¬Clash r.a r.g r.d 3 4 6 u :=
  cut r 3 4 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_6s (r : Model) (z : Fin 11) (b0 : q6792 r) : ¬Clash r.a r.g r.d 4 5 z 6 :=
  cut r 4 5 z 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_6_us (r : Model) (u : Fin 11) (b0 : q6793 r) : ¬Clash r.a r.g r.d 5 4 6 u :=
  cut r 5 4 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_7s (r : Model) (z : Fin 11) (b0 : q6619 r) : ¬Clash r.a r.g r.d 4 2 z 7 :=
  cut r 4 2 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_7_us (r : Model) (u : Fin 11) (b0 : q6617 r) : ¬Clash r.a r.g r.d 2 4 7 u :=
  cut r 2 4 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_7s (r : Model) (z : Fin 11) (b0 : q6798 r) : ¬Clash r.a r.g r.d 4 5 z 7 :=
  cut r 4 5 z 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_7_us (r : Model) (u : Fin 11) (b0 : q6799 r) : ¬Clash r.a r.g r.d 5 4 7 u :=
  cut r 5 4 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_7s (r : Model) (z : Fin 11) (b0 : q6800 r) : ¬Clash r.a r.g r.d 4 6 z 7 :=
  cut r 4 6 z 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_7_us (r : Model) (u : Fin 11) (b0 : q6801 r) : ¬Clash r.a r.g r.d 6 4 7 u :=
  cut r 6 4 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_z_7s (r : Model) (z : Fin 11) (b0 : q6802 r) : ¬Clash r.a r.g r.d 4 8 z 7 :=
  cut r 4 8 z 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_9_z_7s (r : Model) (z : Fin 11) (b0 : q6803 r) : ¬Clash r.a r.g r.d 4 9 z 7 :=
  cut r 4 9 z 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_10_us (r : Model) (u : Fin 11) (b0 : q6638 r) : ¬Clash r.a r.g r.d 0 7 10 u :=
  cut r 0 7 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_7s (r : Model) (z : Fin 11) (b0 : q6639 r) : ¬Clash r.a r.g r.d 0 10 z 7 :=
  cut r 0 10 z 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_7s (r : Model) (z : Fin 11) (b0 : q6640 r) : ¬Clash r.a r.g r.d 1 10 z 7 :=
  cut r 1 10 z 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_10_z_7s (r : Model) (z : Fin 11) (b0 : q6804 r) : ¬Clash r.a r.g r.d 4 10 z 7 :=
  cut r 4 10 z 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut7_0_z_10s (r : Model) (z : Fin 11) (b0 : q6642 r) : ¬Clash r.a r.g r.d 7 0 z 10 :=
  cut r 7 0 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_2_z_8s (r : Model) (z : Fin 11) (b0 : q6518 r) : ¬Clash r.a r.g r.d 0 2 z 8 :=
  cut r 0 2 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_8s (r : Model) (z : Fin 11) (b0 : q6751 r) : ¬Clash r.a r.g r.d 1 2 z 8 :=
  cut r 1 2 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_8s (r : Model) (z : Fin 11) (b0 : q6650 r) : ¬Clash r.a r.g r.d 4 2 z 8 :=
  cut r 4 2 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_8_us (r : Model) (u : Fin 11) (b0 : q6521 r) : ¬Clash r.a r.g r.d 2 0 8 u :=
  cut r 2 0 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_8_us (r : Model) (u : Fin 11) (b0 : q6752 r) : ¬Clash r.a r.g r.d 2 1 8 u :=
  cut r 2 1 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_8_us (r : Model) (u : Fin 11) (b0 : q6648 r) : ¬Clash r.a r.g r.d 2 4 8 u :=
  cut r 2 4 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_8s (r : Model) (z : Fin 11) (b0 : q6805 r) : ¬Clash r.a r.g r.d 4 5 z 8 :=
  cut r 4 5 z 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_8_us (r : Model) (u : Fin 11) (b0 : q6806 r) : ¬Clash r.a r.g r.d 5 4 8 u :=
  cut r 5 4 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_8s (r : Model) (z : Fin 11) (b0 : q6807 r) : ¬Clash r.a r.g r.d 4 6 z 8 :=
  cut r 4 6 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_8_us (r : Model) (u : Fin 11) (b0 : q6808 r) : ¬Clash r.a r.g r.d 6 4 8 u :=
  cut r 6 4 8 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_z_8s (r : Model) (z : Fin 11) (b0 : q6809 r) : ¬Clash r.a r.g r.d 4 7 z 8 :=
  cut r 4 7 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_8_us (r : Model) (u : Fin 11) (b0 : q6810 r) : ¬Clash r.a r.g r.d 7 4 8 u :=
  cut r 7 4 8 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_9_us (r : Model) (u : Fin 11) (b0 : q6663 r) : ¬Clash r.a r.g r.d 0 8 9 u :=
  cut r 0 8 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_z_8s (r : Model) (z : Fin 11) (b0 : q6664 r) : ¬Clash r.a r.g r.d 0 9 z 8 :=
  cut r 0 9 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_z_8s (r : Model) (z : Fin 11) (b0 : q6665 r) : ¬Clash r.a r.g r.d 1 9 z 8 :=
  cut r 1 9 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_9_z_8s (r : Model) (z : Fin 11) (b0 : q6811 r) : ¬Clash r.a r.g r.d 4 9 z 8 :=
  cut r 4 9 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_10_us (r : Model) (u : Fin 11) (b0 : q6667 r) : ¬Clash r.a r.g r.d 0 8 10 u :=
  cut r 0 8 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_8s (r : Model) (z : Fin 11) (b0 : q6668 r) : ¬Clash r.a r.g r.d 0 10 z 8 :=
  cut r 0 10 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_8s (r : Model) (z : Fin 11) (b0 : q6669 r) : ¬Clash r.a r.g r.d 1 10 z 8 :=
  cut r 1 10 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_10_z_8s (r : Model) (z : Fin 11) (b0 : q6812 r) : ¬Clash r.a r.g r.d 4 10 z 8 :=
  cut r 4 10 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_2_z_9s (r : Model) (z : Fin 11) (b0 : q6524 r) : ¬Clash r.a r.g r.d 0 2 z 9 :=
  cut r 0 2 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_9s (r : Model) (z : Fin 11) (b0 : q6763 r) : ¬Clash r.a r.g r.d 1 2 z 9 :=
  cut r 1 2 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_9s (r : Model) (z : Fin 11) (b0 : q6678 r) : ¬Clash r.a r.g r.d 4 2 z 9 :=
  cut r 4 2 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_9_us (r : Model) (u : Fin 11) (b0 : q6527 r) : ¬Clash r.a r.g r.d 2 0 9 u :=
  cut r 2 0 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_9_us (r : Model) (u : Fin 11) (b0 : q6764 r) : ¬Clash r.a r.g r.d 2 1 9 u :=
  cut r 2 1 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_9_us (r : Model) (u : Fin 11) (b0 : q6676 r) : ¬Clash r.a r.g r.d 2 4 9 u :=
  cut r 2 4 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_9s (r : Model) (z : Fin 11) (b0 : q6813 r) : ¬Clash r.a r.g r.d 4 5 z 9 :=
  cut r 4 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_9_us (r : Model) (u : Fin 11) (b0 : q6814 r) : ¬Clash r.a r.g r.d 5 4 9 u :=
  cut r 5 4 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_6_us (r : Model) (u : Fin 11) (b0 : q6603 r) : ¬Clash r.a r.g r.d 0 9 6 u :=
  cut r 0 9 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_z_9s (r : Model) (z : Fin 11) (b0 : q6602 r) : ¬Clash r.a r.g r.d 0 6 z 9 :=
  cut r 0 6 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_z_9s (r : Model) (z : Fin 11) (b0 : q6683 r) : ¬Clash r.a r.g r.d 1 6 z 9 :=
  cut r 1 6 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_9s (r : Model) (z : Fin 11) (b0 : q6815 r) : ¬Clash r.a r.g r.d 4 6 z 9 :=
  cut r 4 6 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_9_us (r : Model) (u : Fin 11) (b0 : q6606 r) : ¬Clash r.a r.g r.d 6 0 9 u :=
  cut r 6 0 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut6_1_9_us (r : Model) (u : Fin 11) (b0 : q6685 r) : ¬Clash r.a r.g r.d 6 1 9 u :=
  cut r 6 1 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_9_us (r : Model) (u : Fin 11) (b0 : q6816 r) : ¬Clash r.a r.g r.d 6 4 9 u :=
  cut r 6 4 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_7_us (r : Model) (u : Fin 11) (b0 : q6634 r) : ¬Clash r.a r.g r.d 0 9 7 u :=
  cut r 0 9 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_z_9s (r : Model) (z : Fin 11) (b0 : q6633 r) : ¬Clash r.a r.g r.d 0 7 z 9 :=
  cut r 0 7 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_z_9s (r : Model) (z : Fin 11) (b0 : q6687 r) : ¬Clash r.a r.g r.d 1 7 z 9 :=
  cut r 1 7 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_z_9s (r : Model) (z : Fin 11) (b0 : q6817 r) : ¬Clash r.a r.g r.d 4 7 z 9 :=
  cut r 4 7 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_0_9_us (r : Model) (u : Fin 11) (b0 : q6637 r) : ¬Clash r.a r.g r.d 7 0 9 u :=
  cut r 7 0 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut7_1_9_us (r : Model) (u : Fin 11) (b0 : q6689 r) : ¬Clash r.a r.g r.d 7 1 9 u :=
  cut r 7 1 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_9_us (r : Model) (u : Fin 11) (b0 : q6818 r) : ¬Clash r.a r.g r.d 7 4 9 u :=
  cut r 7 4 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_10_z_9s (r : Model) (z : Fin 11) (b0 : q6820 r) : ¬Clash r.a r.g r.d 4 10 z 9 :=
  cut r 4 10 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_2_z_10s (r : Model) (z : Fin 11) (b0 : q6530 r) : ¬Clash r.a r.g r.d 0 2 z 10 :=
  cut r 0 2 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_z_10s (r : Model) (z : Fin 11) (b0 : q6775 r) : ¬Clash r.a r.g r.d 1 2 z 10 :=
  cut r 1 2 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_z_10s (r : Model) (z : Fin 11) (b0 : q6704 r) : ¬Clash r.a r.g r.d 4 2 z 10 :=
  cut r 4 2 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_0_10_us (r : Model) (u : Fin 11) (b0 : q6533 r) : ¬Clash r.a r.g r.d 2 0 10 u :=
  cut r 2 0 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_10_us (r : Model) (u : Fin 11) (b0 : q6776 r) : ¬Clash r.a r.g r.d 2 1 10 u :=
  cut r 2 1 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_4_10_us (r : Model) (u : Fin 11) (b0 : q6702 r) : ¬Clash r.a r.g r.d 2 4 10 u :=
  cut r 2 4 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_z_10s (r : Model) (z : Fin 11) (b0 : q6821 r) : ¬Clash r.a r.g r.d 4 5 z 10 :=
  cut r 4 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_4_10_us (r : Model) (u : Fin 11) (b0 : q6822 r) : ¬Clash r.a r.g r.d 5 4 10 u :=
  cut r 5 4 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_6_z_10s (r : Model) (z : Fin 11) (b0 : q6823 r) : ¬Clash r.a r.g r.d 4 6 z 10 :=
  cut r 4 6 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_4_10_us (r : Model) (u : Fin 11) (b0 : q6824 r) : ¬Clash r.a r.g r.d 6 4 10 u :=
  cut r 6 4 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_z_10s (r : Model) (z : Fin 11) (b0 : q6825 r) : ¬Clash r.a r.g r.d 4 7 z 10 :=
  cut r 4 7 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_4_10_us (r : Model) (u : Fin 11) (b0 : q6826 r) : ¬Clash r.a r.g r.d 7 4 10 u :=
  cut r 7 4 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_8_z_10s (r : Model) (z : Fin 11) (b0 : q6827 r) : ¬Clash r.a r.g r.d 4 8 z 10 :=
  cut r 4 8 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_9_z_10s (r : Model) (z : Fin 11) (b0 : q6828 r) : ¬Clash r.a r.g r.d 4 9 z 10 :=
  cut r 4 9 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_4_z_5s (r : Model) (z : Fin 11) (b0 : q6535 r) : ¬Clash r.a r.g r.d 0 4 z 5 :=
  cut r 0 4 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_5s (r : Model) (z : Fin 11) (b0 : q6551 r) : ¬Clash r.a r.g r.d 1 4 z 5 :=
  cut r 1 4 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_5_us (r : Model) (u : Fin 11) (b0 : q6536 r) : ¬Clash r.a r.g r.d 4 0 5 u :=
  cut r 4 0 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_5_us (r : Model) (u : Fin 11) (b0 : q6553 r) : ¬Clash r.a r.g r.d 4 1 5 u :=
  cut r 4 1 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_5_us (r : Model) (u : Fin 11) (b0 : q6554 r) : ¬Clash r.a r.g r.d 4 2 5 u :=
  cut r 4 2 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_z_5s (r : Model) (z : Fin 11) (b0 : q6552 r) : ¬Clash r.a r.g r.d 2 4 z 5 :=
  cut r 2 4 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_5_us (r : Model) (u : Fin 11) (b0 : q6724 r) : ¬Clash r.a r.g r.d 4 3 5 u :=
  cut r 4 3 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_z_5s (r : Model) (z : Fin 11) (b0 : q6723 r) : ¬Clash r.a r.g r.d 3 4 z 5 :=
  cut r 3 4 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_6_5s (r : Model) (b0 : q6849 r) : ¬Clash r.a r.g r.d 0 4 6 5 :=
  cut r 0 4 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_5_6s (r : Model) (b0 : q6850 r) : ¬Clash r.a r.g r.d 4 0 5 6 :=
  cut r 4 0 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_6_5_us (r : Model) (u : Fin 11) (b0 : q6787 r) : ¬Clash r.a r.g r.d 4 6 5 u :=
  cut r 4 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_7_5s (r : Model) (b0 : q6851 r) : ¬Clash r.a r.g r.d 0 4 7 5 :=
  cut r 0 4 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_5_7s (r : Model) (b0 : q6852 r) : ¬Clash r.a r.g r.d 4 0 5 7 :=
  cut r 4 0 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_7_5_us (r : Model) (u : Fin 11) (b0 : q6788 r) : ¬Clash r.a r.g r.d 4 7 5 u :=
  cut r 4 7 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_6s (r : Model) (z : Fin 11) (b0 : q6591 r) : ¬Clash r.a r.g r.d 5 2 z 6 :=
  cut r 5 2 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_6_us (r : Model) (u : Fin 11) (b0 : q6589 r) : ¬Clash r.a r.g r.d 2 5 6 u :=
  cut r 2 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_z_6s (r : Model) (z : Fin 11) (b0 : q6735 r) : ¬Clash r.a r.g r.d 5 3 z 6 :=
  cut r 5 3 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_6_us (r : Model) (u : Fin 11) (b0 : q6734 r) : ¬Clash r.a r.g r.d 3 5 6 u :=
  cut r 3 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_7_5s (r : Model) (b0 : q6859 r) : ¬Clash r.a r.g r.d 0 6 7 5 :=
  cut r 0 6 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_z_6s (r : Model) (z : Fin 11) (b0 : q6860 r) : ¬Clash r.a r.g r.d 5 7 z 6 :=
  cut r 5 7 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_8_5s (r : Model) (b0 : q6861 r) : ¬Clash r.a r.g r.d 0 6 8 5 :=
  cut r 0 6 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_z_6s (r : Model) (z : Fin 11) (b0 : q6862 r) : ¬Clash r.a r.g r.d 5 8 z 6 :=
  cut r 5 8 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_10_5s (r : Model) (b0 : q6865 r) : ¬Clash r.a r.g r.d 0 6 10 5 :=
  cut r 0 6 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_10_z_6s (r : Model) (z : Fin 11) (b0 : q6866 r) : ¬Clash r.a r.g r.d 5 10 z 6 :=
  cut r 5 10 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_2_z_7s (r : Model) (z : Fin 11) (b0 : q6623 r) : ¬Clash r.a r.g r.d 5 2 z 7 :=
  cut r 5 2 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_7_us (r : Model) (u : Fin 11) (b0 : q6621 r) : ¬Clash r.a r.g r.d 2 5 7 u :=
  cut r 2 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_7s (r : Model) (z : Fin 11) (b0 : q6513 r) : ¬Clash r.a r.g r.d 0 3 z 7 :=
  cut r 0 3 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_7s (r : Model) (z : Fin 11) (b0 : q6612 r) : ¬Clash r.a r.g r.d 1 3 z 7 :=
  cut r 1 3 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_z_7s (r : Model) (z : Fin 11) (b0 : q6745 r) : ¬Clash r.a r.g r.d 5 3 z 7 :=
  cut r 5 3 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_7_us (r : Model) (u : Fin 11) (b0 : q6516 r) : ¬Clash r.a r.g r.d 3 0 7 u :=
  cut r 3 0 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_7_us (r : Model) (u : Fin 11) (b0 : q6614 r) : ¬Clash r.a r.g r.d 3 1 7 u :=
  cut r 3 1 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_7_us (r : Model) (u : Fin 11) (b0 : q6744 r) : ¬Clash r.a r.g r.d 3 5 7 u :=
  cut r 3 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_z_7s (r : Model) (z : Fin 11) (b0 : q6539 r) : ¬Clash r.a r.g r.d 0 4 z 7 :=
  cut r 0 4 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_7s (r : Model) (z : Fin 11) (b0 : q6616 r) : ¬Clash r.a r.g r.d 1 4 z 7 :=
  cut r 1 4 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_z_7s (r : Model) (z : Fin 11) (b0 : q6799 r) : ¬Clash r.a r.g r.d 5 4 z 7 :=
  cut r 5 4 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_7_us (r : Model) (u : Fin 11) (b0 : q6540 r) : ¬Clash r.a r.g r.d 4 0 7 u :=
  cut r 4 0 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_7_us (r : Model) (u : Fin 11) (b0 : q6618 r) : ¬Clash r.a r.g r.d 4 1 7 u :=
  cut r 4 1 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_7_us (r : Model) (u : Fin 11) (b0 : q6798 r) : ¬Clash r.a r.g r.d 4 5 7 u :=
  cut r 4 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_z_5s (r : Model) (z : Fin 11) (b0 : q6788 r) : ¬Clash r.a r.g r.d 4 7 z 5 :=
  cut r 4 7 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_6_5s (r : Model) (b0 : q6867 r) : ¬Clash r.a r.g r.d 0 7 6 5 :=
  cut r 0 7 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_z_7s (r : Model) (z : Fin 11) (b0 : q6868 r) : ¬Clash r.a r.g r.d 5 6 z 7 :=
  cut r 5 6 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_7_us (r : Model) (u : Fin 11) (b0 : q6869 r) : ¬Clash r.a r.g r.d 6 5 7 u :=
  cut r 6 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_8_5s (r : Model) (b0 : q6870 r) : ¬Clash r.a r.g r.d 0 7 8 5 :=
  cut r 0 7 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_z_7s (r : Model) (z : Fin 11) (b0 : q6871 r) : ¬Clash r.a r.g r.d 5 8 z 7 :=
  cut r 5 8 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_8s (r : Model) (z : Fin 11) (b0 : q6654 r) : ¬Clash r.a r.g r.d 5 2 z 8 :=
  cut r 5 2 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_8_us (r : Model) (u : Fin 11) (b0 : q6652 r) : ¬Clash r.a r.g r.d 2 5 8 u :=
  cut r 2 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_8s (r : Model) (z : Fin 11) (b0 : q6519 r) : ¬Clash r.a r.g r.d 0 3 z 8 :=
  cut r 0 3 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_8s (r : Model) (z : Fin 11) (b0 : q6643 r) : ¬Clash r.a r.g r.d 1 3 z 8 :=
  cut r 1 3 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_z_8s (r : Model) (z : Fin 11) (b0 : q6756 r) : ¬Clash r.a r.g r.d 5 3 z 8 :=
  cut r 5 3 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_us (r : Model) (u : Fin 11) (b0 : q6522 r) : ¬Clash r.a r.g r.d 3 0 8 u :=
  cut r 3 0 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_8_us (r : Model) (u : Fin 11) (b0 : q6645 r) : ¬Clash r.a r.g r.d 3 1 8 u :=
  cut r 3 1 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_8_us (r : Model) (u : Fin 11) (b0 : q6755 r) : ¬Clash r.a r.g r.d 3 5 8 u :=
  cut r 3 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_z_5s (r : Model) (z : Fin 11) (b0 : q6727 r) : ¬Clash r.a r.g r.d 3 8 z 5 :=
  cut r 3 8 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_z_8s (r : Model) (z : Fin 11) (b0 : q6541 r) : ¬Clash r.a r.g r.d 0 4 z 8 :=
  cut r 0 4 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_8s (r : Model) (z : Fin 11) (b0 : q6647 r) : ¬Clash r.a r.g r.d 1 4 z 8 :=
  cut r 1 4 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_z_8s (r : Model) (z : Fin 11) (b0 : q6806 r) : ¬Clash r.a r.g r.d 5 4 z 8 :=
  cut r 5 4 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_8_us (r : Model) (u : Fin 11) (b0 : q6542 r) : ¬Clash r.a r.g r.d 4 0 8 u :=
  cut r 4 0 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_8_us (r : Model) (u : Fin 11) (b0 : q6649 r) : ¬Clash r.a r.g r.d 4 1 8 u :=
  cut r 4 1 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_8_us (r : Model) (u : Fin 11) (b0 : q6805 r) : ¬Clash r.a r.g r.d 4 5 8 u :=
  cut r 4 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_z_5s (r : Model) (z : Fin 11) (b0 : q6789 r) : ¬Clash r.a r.g r.d 4 8 z 5 :=
  cut r 4 8 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_6_5s (r : Model) (b0 : q6876 r) : ¬Clash r.a r.g r.d 0 8 6 5 :=
  cut r 0 8 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_z_8s (r : Model) (z : Fin 11) (b0 : q6877 r) : ¬Clash r.a r.g r.d 5 6 z 8 :=
  cut r 5 6 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_8_us (r : Model) (u : Fin 11) (b0 : q6878 r) : ¬Clash r.a r.g r.d 6 5 8 u :=
  cut r 6 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_7_5s (r : Model) (b0 : q6879 r) : ¬Clash r.a r.g r.d 0 8 7 5 :=
  cut r 0 8 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_z_8s (r : Model) (z : Fin 11) (b0 : q6880 r) : ¬Clash r.a r.g r.d 5 7 z 8 :=
  cut r 5 7 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_5_8_us (r : Model) (u : Fin 11) (b0 : q6881 r) : ¬Clash r.a r.g r.d 7 5 8 u :=
  cut r 7 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_6_5s (r : Model) (b0 : q6886 r) : ¬Clash r.a r.g r.d 0 9 6 5 :=
  cut r 0 9 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_z_9s (r : Model) (z : Fin 11) (b0 : q6887 r) : ¬Clash r.a r.g r.d 5 6 z 9 :=
  cut r 5 6 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_9_us (r : Model) (u : Fin 11) (b0 : q6888 r) : ¬Clash r.a r.g r.d 6 5 9 u :=
  cut r 6 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_7_5s (r : Model) (b0 : q6889 r) : ¬Clash r.a r.g r.d 0 9 7 5 :=
  cut r 0 9 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_z_9s (r : Model) (z : Fin 11) (b0 : q6890 r) : ¬Clash r.a r.g r.d 5 7 z 9 :=
  cut r 5 7 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_5_9_us (r : Model) (u : Fin 11) (b0 : q6891 r) : ¬Clash r.a r.g r.d 7 5 9 u :=
  cut r 7 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_8_5s (r : Model) (b0 : q6892 r) : ¬Clash r.a r.g r.d 0 9 8 5 :=
  cut r 0 9 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_z_9s (r : Model) (z : Fin 11) (b0 : q6893 r) : ¬Clash r.a r.g r.d 5 8 z 9 :=
  cut r 5 8 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_5s (r : Model) (b0 : q6896 r) : ¬Clash r.a r.g r.d 0 10 6 5 :=
  cut r 0 10 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_6_z_10s (r : Model) (z : Fin 11) (b0 : q6897 r) : ¬Clash r.a r.g r.d 5 6 z 10 :=
  cut r 5 6 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_5_10_us (r : Model) (u : Fin 11) (b0 : q6898 r) : ¬Clash r.a r.g r.d 6 5 10 u :=
  cut r 6 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_7_5s (r : Model) (b0 : q6899 r) : ¬Clash r.a r.g r.d 0 10 7 5 :=
  cut r 0 10 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_7_z_10s (r : Model) (z : Fin 11) (b0 : q6900 r) : ¬Clash r.a r.g r.d 5 7 z 10 :=
  cut r 5 7 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_5_10_us (r : Model) (u : Fin 11) (b0 : q6901 r) : ¬Clash r.a r.g r.d 7 5 10 u :=
  cut r 7 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_8_5s (r : Model) (b0 : q6902 r) : ¬Clash r.a r.g r.d 0 10 8 5 :=
  cut r 0 10 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_8_z_10s (r : Model) (z : Fin 11) (b0 : q6903 r) : ¬Clash r.a r.g r.d 5 8 z 10 :=
  cut r 5 8 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_10_9_5s (r : Model) (b0 : q6904 r) : ¬Clash r.a r.g r.d 0 10 9 5 :=
  cut r 0 10 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_9_z_10s (r : Model) (z : Fin 11) (b0 : q6905 r) : ¬Clash r.a r.g r.d 5 9 z 10 :=
  cut r 5 9 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_4_z_6s (r : Model) (z : Fin 11) (b0 : q6537 r) : ¬Clash r.a r.g r.d 0 4 z 6 :=
  cut r 0 4 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_6s (r : Model) (z : Fin 11) (b0 : q6584 r) : ¬Clash r.a r.g r.d 1 4 z 6 :=
  cut r 1 4 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_6_us (r : Model) (u : Fin 11) (b0 : q6538 r) : ¬Clash r.a r.g r.d 4 0 6 u :=
  cut r 4 0 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_6_us (r : Model) (u : Fin 11) (b0 : q6586 r) : ¬Clash r.a r.g r.d 4 1 6 u :=
  cut r 4 1 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_6_us (r : Model) (u : Fin 11) (b0 : q6587 r) : ¬Clash r.a r.g r.d 4 2 6 u :=
  cut r 4 2 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_z_6s (r : Model) (z : Fin 11) (b0 : q6585 r) : ¬Clash r.a r.g r.d 2 4 z 6 :=
  cut r 2 4 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_5_6s (r : Model) (b0 : q6849 r) : ¬Clash r.a r.g r.d 0 4 5 6 :=
  cut r 0 4 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_6_5s (r : Model) (b0 : q6850 r) : ¬Clash r.a r.g r.d 4 0 6 5 :=
  cut r 4 0 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_5_6_us (r : Model) (u : Fin 11) (b0 : q6792 r) : ¬Clash r.a r.g r.d 4 5 6 u :=
  cut r 4 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_z_6s (r : Model) (z : Fin 11) (b0 : q6793 r) : ¬Clash r.a r.g r.d 5 4 z 6 :=
  cut r 5 4 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_7_6s (r : Model) (b0 : q6922 r) : ¬Clash r.a r.g r.d 0 4 7 6 :=
  cut r 0 4 7 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_6_7s (r : Model) (b0 : q6923 r) : ¬Clash r.a r.g r.d 4 0 6 7 :=
  cut r 4 0 6 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_7_6_us (r : Model) (u : Fin 11) (b0 : q6794 r) : ¬Clash r.a r.g r.d 4 7 6 u :=
  cut r 4 7 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_9_6s (r : Model) (b0 : q6926 r) : ¬Clash r.a r.g r.d 0 4 9 6 :=
  cut r 0 4 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_6_9s (r : Model) (b0 : q6927 r) : ¬Clash r.a r.g r.d 4 0 6 9 :=
  cut r 4 0 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_9_6_us (r : Model) (u : Fin 11) (b0 : q6796 r) : ¬Clash r.a r.g r.d 4 9 6 u :=
  cut r 4 9 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_5_us (r : Model) (u : Fin 11) (b0 : q6558 r) : ¬Clash r.a r.g r.d 2 6 5 u :=
  cut r 2 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_7_6s (r : Model) (b0 : q6930 r) : ¬Clash r.a r.g r.d 0 5 7 6 :=
  cut r 0 5 7 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_6_7s (r : Model) (b0 : q6931 r) : ¬Clash r.a r.g r.d 5 0 6 7 :=
  cut r 5 0 6 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut5_7_6_us (r : Model) (u : Fin 11) (b0 : q6860 r) : ¬Clash r.a r.g r.d 5 7 6 u :=
  cut r 5 7 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_8_6s (r : Model) (b0 : q6932 r) : ¬Clash r.a r.g r.d 0 5 8 6 :=
  cut r 0 5 8 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_6_8s (r : Model) (b0 : q6933 r) : ¬Clash r.a r.g r.d 5 0 6 8 :=
  cut r 5 0 6 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut5_8_6_us (r : Model) (u : Fin 11) (b0 : q6862 r) : ¬Clash r.a r.g r.d 5 8 6 u :=
  cut r 5 8 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_9_6s (r : Model) (b0 : q6934 r) : ¬Clash r.a r.g r.d 0 5 9 6 :=
  cut r 0 5 9 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_6_9s (r : Model) (b0 : q6935 r) : ¬Clash r.a r.g r.d 5 0 6 9 :=
  cut r 5 0 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut5_9_6_us (r : Model) (u : Fin 11) (b0 : q6864 r) : ¬Clash r.a r.g r.d 5 9 6 u :=
  cut r 5 9 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_z_7s (r : Model) (z : Fin 11) (b0 : q6627 r) : ¬Clash r.a r.g r.d 6 2 z 7 :=
  cut r 6 2 z 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
