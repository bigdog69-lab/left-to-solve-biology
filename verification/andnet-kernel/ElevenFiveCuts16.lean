import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut3_8_z_9s (r : Model) (z : Fin 11) (b0 : q6773 r) : ¬Clash r.a r.g r.d 3 8 z 9 :=
  cut r 3 8 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_z_10s (r : Model) (z : Fin 11) (b0 : q6785 r) : ¬Clash r.a r.g r.d 3 8 z 10 :=
  cut r 3 8 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_z_5s (r : Model) (z : Fin 11) (b0 : q6549 r) : ¬Clash r.a r.g r.d 3 1 z 5 :=
  cut r 3 1 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_5_us (r : Model) (u : Fin 11) (b0 : q6547 r) : ¬Clash r.a r.g r.d 1 3 5 u :=
  cut r 1 3 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_8s (r : Model) (z : Fin 11) (b0 : q6646 r) : ¬Clash r.a r.g r.d 3 2 z 8 :=
  cut r 3 2 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_8_us (r : Model) (u : Fin 11) (b0 : q6644 r) : ¬Clash r.a r.g r.d 2 3 8 u :=
  cut r 2 3 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_9s (r : Model) (z : Fin 11) (b0 : q6674 r) : ¬Clash r.a r.g r.d 3 2 z 9 :=
  cut r 3 2 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_9_us (r : Model) (u : Fin 11) (b0 : q6672 r) : ¬Clash r.a r.g r.d 2 3 9 u :=
  cut r 2 3 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_10s (r : Model) (z : Fin 11) (b0 : q6700 r) : ¬Clash r.a r.g r.d 3 2 z 10 :=
  cut r 3 2 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_3_10_us (r : Model) (u : Fin 11) (b0 : q6698 r) : ¬Clash r.a r.g r.d 2 3 10 u :=
  cut r 2 3 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_6_5s (r : Model) (b0 : q6829 r) : ¬Clash r.a r.g r.d 0 2 6 5 :=
  cut r 0 2 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_5_6s (r : Model) (b0 : q6830 r) : ¬Clash r.a r.g r.d 2 0 5 6 :=
  cut r 2 0 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_z_6s (r : Model) (z : Fin 11) (b0 : q6582 r) : ¬Clash r.a r.g r.d 3 1 z 6 :=
  cut r 3 1 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_6_us (r : Model) (u : Fin 11) (b0 : q6580 r) : ¬Clash r.a r.g r.d 1 3 6 u :=
  cut r 1 3 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_z_7s (r : Model) (z : Fin 11) (b0 : q6614 r) : ¬Clash r.a r.g r.d 3 1 z 7 :=
  cut r 3 1 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_7_us (r : Model) (u : Fin 11) (b0 : q6612 r) : ¬Clash r.a r.g r.d 1 3 7 u :=
  cut r 1 3 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_z_8s (r : Model) (z : Fin 11) (b0 : q6645 r) : ¬Clash r.a r.g r.d 3 1 z 8 :=
  cut r 3 1 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_8_us (r : Model) (u : Fin 11) (b0 : q6643 r) : ¬Clash r.a r.g r.d 1 3 8 u :=
  cut r 1 3 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_10_5s (r : Model) (b0 : q6884 r) : ¬Clash r.a r.g r.d 0 8 10 5 :=
  cut r 0 8 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_10_z_8s (r : Model) (z : Fin 11) (b0 : q6885 r) : ¬Clash r.a r.g r.d 5 10 z 8 :=
  cut r 5 10 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_9_10_5s (r : Model) (b0 : q6894 r) : ¬Clash r.a r.g r.d 0 9 10 5 :=
  cut r 0 9 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut5_2_z_10s (r : Model) (z : Fin 11) (b0 : q6708 r) : ¬Clash r.a r.g r.d 5 2 z 10 :=
  cut r 5 2 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_5_10_us (r : Model) (u : Fin 11) (b0 : q6706 r) : ¬Clash r.a r.g r.d 2 5 10 u :=
  cut r 2 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_2_z_9s (r : Model) (z : Fin 11) (b0 : q6686 r) : ¬Clash r.a r.g r.d 6 2 z 9 :=
  cut r 6 2 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_9_us (r : Model) (u : Fin 11) (b0 : q6684 r) : ¬Clash r.a r.g r.d 2 6 9 u :=
  cut r 2 6 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_5_6s (r : Model) (b0 : q6896 r) : ¬Clash r.a r.g r.d 0 10 5 6 :=
  cut r 0 10 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_6_9_7s (r : Model) (b0 : q6991 r) : ¬Clash r.a r.g r.d 0 6 9 7 :=
  cut r 0 6 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_7_9s (r : Model) (b0 : q6992 r) : ¬Clash r.a r.g r.d 6 0 7 9 :=
  cut r 6 0 7 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut7_4_z_10s (r : Model) (z : Fin 11) (b0 : q6826 r) : ¬Clash r.a r.g r.d 7 4 z 10 :=
  cut r 7 4 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_7_10_us (r : Model) (u : Fin 11) (b0 : q6825 r) : ¬Clash r.a r.g r.d 4 7 10 u :=
  cut r 4 7 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_5_7s (r : Model) (b0 : q6899 r) : ¬Clash r.a r.g r.d 0 10 5 7 :=
  cut r 0 10 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_4_5_8s (r : Model) (b0 : q6853 r) : ¬Clash r.a r.g r.d 0 4 5 8 :=
  cut r 0 4 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_8_5s (r : Model) (b0 : q6854 r) : ¬Clash r.a r.g r.d 4 0 8 5 :=
  cut r 4 0 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_8_5_us (r : Model) (u : Fin 11) (b0 : q6568 r) : ¬Clash r.a r.g r.d 2 8 5 u :=
  cut r 2 8 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_6_us (r : Model) (u : Fin 11) (b0 : q6599 r) : ¬Clash r.a r.g r.d 1 8 6 u :=
  cut r 1 8 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_7_us (r : Model) (u : Fin 11) (b0 : q6630 r) : ¬Clash r.a r.g r.d 1 8 7 u :=
  cut r 1 8 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_10_8s (r : Model) (b0 : q7022 r) : ¬Clash r.a r.g r.d 0 7 10 8 :=
  cut r 0 7 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_9_5_8s (r : Model) (b0 : q6892 r) : ¬Clash r.a r.g r.d 0 9 5 8 :=
  cut r 0 9 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_8s (r : Model) (b0 : q6961 r) : ¬Clash r.a r.g r.d 0 10 6 8 :=
  cut r 0 10 6 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_8_10_us (r : Model) (u : Fin 11) (b0 : q6962 r) : ¬Clash r.a r.g r.d 6 8 10 u :=
  cut r 6 8 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_7_8s (r : Model) (b0 : q6999 r) : ¬Clash r.a r.g r.d 0 10 7 8 :=
  cut r 0 10 7 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_9_5_us (r : Model) (u : Fin 11) (b0 : q6572 r) : ¬Clash r.a r.g r.d 1 9 5 u :=
  cut r 1 9 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_5_us (r : Model) (u : Fin 11) (b0 : q6573 r) : ¬Clash r.a r.g r.d 2 9 5 u :=
  cut r 2 9 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_6_us (r : Model) (u : Fin 11) (b0 : q6604 r) : ¬Clash r.a r.g r.d 1 9 6 u :=
  cut r 1 9 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_7_9s (r : Model) (b0 : q6991 r) : ¬Clash r.a r.g r.d 0 6 7 9 :=
  cut r 0 6 7 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_9_7s (r : Model) (b0 : q6992 r) : ¬Clash r.a r.g r.d 6 0 9 7 :=
  cut r 6 0 9 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_9_8_us (r : Model) (u : Fin 11) (b0 : q6666 r) : ¬Clash r.a r.g r.d 2 9 8 u :=
  cut r 2 9 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_6_9s (r : Model) (b0 : q6947 r) : ¬Clash r.a r.g r.d 0 8 6 9 :=
  cut r 0 8 6 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_10_9s (r : Model) (b0 : q7036 r) : ¬Clash r.a r.g r.d 0 8 10 9 :=
  cut r 0 8 10 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_z_10s (r : Model) (z : Fin 11) (b0 : q6699 r) : ¬Clash r.a r.g r.d 3 1 z 10 :=
  cut r 3 1 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_10_us (r : Model) (u : Fin 11) (b0 : q6697 r) : ¬Clash r.a r.g r.d 1 3 10 u :=
  cut r 1 3 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_9_10s (r : Model) (b0 : q7025 r) : ¬Clash r.a r.g r.d 0 2 9 10 :=
  cut r 0 2 9 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_0_10_9s (r : Model) (b0 : q7026 r) : ¬Clash r.a r.g r.d 2 0 10 9 :=
  cut r 2 0 10 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_9_10_us (r : Model) (u : Fin 11) (b0 : q6720 r) : ¬Clash r.a r.g r.d 2 9 10 u :=
  cut r 2 9 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut0_4_5_10s (r : Model) (b0 : q6857 r) : ¬Clash r.a r.g r.d 0 4 5 10 :=
  cut r 0 4 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_0_10_5s (r : Model) (b0 : q6858 r) : ¬Clash r.a r.g r.d 4 0 10 5 :=
  cut r 4 0 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_4_7_10s (r : Model) (b0 : q6981 r) : ¬Clash r.a r.g r.d 0 4 7 10 :=
  cut r 0 4 7 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_0_10_7s (r : Model) (b0 : q6982 r) : ¬Clash r.a r.g r.d 4 0 10 7 :=
  cut r 4 0 10 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_5_us (r : Model) (u : Fin 11) (b0 : q6577 r) : ¬Clash r.a r.g r.d 1 10 5 u :=
  cut r 1 10 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_5_8_10s (r : Model) (b0 : q7015 r) : ¬Clash r.a r.g r.d 0 5 8 10 :=
  cut r 0 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_0_10_8s (r : Model) (b0 : q7016 r) : ¬Clash r.a r.g r.d 5 0 10 8 :=
  cut r 5 0 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_8_10_us (r : Model) (u : Fin 11) (b0 : q6903 r) : ¬Clash r.a r.g r.d 5 8 10 u :=
  cut r 5 8 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_10_6_us (r : Model) (u : Fin 11) (b0 : q6610 r) : ¬Clash r.a r.g r.d 2 10 6 u :=
  cut r 2 10 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_8_us (r : Model) (u : Fin 11) (b0 : q6669 r) : ¬Clash r.a r.g r.d 1 10 8 u :=
  cut r 1 10 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_8_us (r : Model) (u : Fin 11) (b0 : q6670 r) : ¬Clash r.a r.g r.d 2 10 8 u :=
  cut r 2 10 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_1_z_9s (r : Model) (z : Fin 11) (b0 : q6673 r) : ¬Clash r.a r.g r.d 3 1 z 9 :=
  cut r 3 1 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_9_us (r : Model) (u : Fin 11) (b0 : q6671 r) : ¬Clash r.a r.g r.d 1 3 9 u :=
  cut r 1 3 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_10_9_us (r : Model) (u : Fin 11) (b0 : q6695 r) : ¬Clash r.a r.g r.d 1 10 9 u :=
  cut r 1 10 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_9_us (r : Model) (u : Fin 11) (b0 : q6696 r) : ¬Clash r.a r.g r.d 2 10 9 u :=
  cut r 2 10 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_9_5_10s (r : Model) (b0 : q6894 r) : ¬Clash r.a r.g r.d 0 9 5 10 :=
  cut r 0 9 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_z_7s (r : Model) (z : Fin 11) (b0 : q6743 r) : ¬Clash r.a r.g r.d 4 3 z 7 :=
  cut r 4 3 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_7_us (r : Model) (u : Fin 11) (b0 : q6742 r) : ¬Clash r.a r.g r.d 3 4 7 u :=
  cut r 3 4 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_5_6s (r : Model) (b0 : q6839 r) : ¬Clash r.a r.g r.d 0 3 5 6 :=
  cut r 0 3 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_6_5s (r : Model) (b0 : q6840 r) : ¬Clash r.a r.g r.d 3 0 6 5 :=
  cut r 3 0 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_3_z_8s (r : Model) (z : Fin 11) (b0 : q6754 r) : ¬Clash r.a r.g r.d 4 3 z 8 :=
  cut r 4 3 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_8_us (r : Model) (u : Fin 11) (b0 : q6753 r) : ¬Clash r.a r.g r.d 3 4 8 u :=
  cut r 3 4 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_9_7s (r : Model) (b0 : q7057 r) : ¬Clash r.a r.g r.d 0 1 9 7 :=
  cut r 0 1 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_7_9s (r : Model) (b0 : q7058 r) : ¬Clash r.a r.g r.d 1 0 7 9 :=
  cut r 1 0 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_7_us (r : Model) (u : Fin 11) (b0 : q6635 r) : ¬Clash r.a r.g r.d 1 9 7 u :=
  cut r 1 9 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_9_7s (r : Model) (b0 : q6973 r) : ¬Clash r.a r.g r.d 0 3 9 7 :=
  cut r 0 3 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_7_9s (r : Model) (b0 : q6974 r) : ¬Clash r.a r.g r.d 3 0 7 9 :=
  cut r 3 0 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_9_7_us (r : Model) (u : Fin 11) (b0 : q6749 r) : ¬Clash r.a r.g r.d 3 9 7 u :=
  cut r 3 9 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_10_7s (r : Model) (b0 : q6975 r) : ¬Clash r.a r.g r.d 0 3 10 7 :=
  cut r 0 3 10 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_0_7_10s (r : Model) (b0 : q6976 r) : ¬Clash r.a r.g r.d 3 0 7 10 :=
  cut r 3 0 7 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_10_7_us (r : Model) (u : Fin 11) (b0 : q6750 r) : ¬Clash r.a r.g r.d 3 10 7 u :=
  cut r 3 10 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_8_9_7s (r : Model) (b0 : q6995 r) : ¬Clash r.a r.g r.d 0 8 9 7 :=
  cut r 0 8 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_9s (r : Model) (z : Fin 11) (b0 : q6766 r) : ¬Clash r.a r.g r.d 4 3 z 9 :=
  cut r 4 3 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_9_us (r : Model) (u : Fin 11) (b0 : q6765 r) : ¬Clash r.a r.g r.d 3 4 9 u :=
  cut r 3 4 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_10s (r : Model) (z : Fin 11) (b0 : q6778 r) : ¬Clash r.a r.g r.d 4 3 z 10 :=
  cut r 4 3 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_4_10_us (r : Model) (u : Fin 11) (b0 : q6777 r) : ¬Clash r.a r.g r.d 3 4 10 u :=
  cut r 3 4 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_6_8s (r : Model) (b0 : q6916 r) : ¬Clash r.a r.g r.d 0 3 6 8 :=
  cut r 0 3 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_6s (r : Model) (b0 : q6917 r) : ¬Clash r.a r.g r.d 3 0 8 6 :=
  cut r 3 0 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_7_8s (r : Model) (b0 : q6971 r) : ¬Clash r.a r.g r.d 0 3 7 8 :=
  cut r 0 3 7 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_7s (r : Model) (b0 : q6972 r) : ¬Clash r.a r.g r.d 3 0 8 7 :=
  cut r 3 0 8 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_8_9_us (r : Model) (u : Fin 11) (b0 : q6773 r) : ¬Clash r.a r.g r.d 3 8 9 u :=
  cut r 3 8 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_10_8s (r : Model) (b0 : q7023 r) : ¬Clash r.a r.g r.d 0 9 10 8 :=
  cut r 0 9 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut3_8_10_us (r : Model) (u : Fin 11) (b0 : q6785 r) : ¬Clash r.a r.g r.d 3 8 10 u :=
  cut r 3 8 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_5_8s (r : Model) (b0 : q6902 r) : ¬Clash r.a r.g r.d 0 10 5 8 :=
  cut r 0 10 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_2_6_9s (r : Model) (b0 : q6910 r) : ¬Clash r.a r.g r.d 0 2 6 9 :=
  cut r 0 2 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_9_6s (r : Model) (b0 : q6911 r) : ¬Clash r.a r.g r.d 2 0 9 6 :=
  cut r 2 0 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_7_9s (r : Model) (b0 : q6973 r) : ¬Clash r.a r.g r.d 0 3 7 9 :=
  cut r 0 3 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_9_7s (r : Model) (b0 : q6974 r) : ¬Clash r.a r.g r.d 3 0 9 7 :=
  cut r 3 0 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_8_9s (r : Model) (b0 : q7005 r) : ¬Clash r.a r.g r.d 0 3 8 9 :=
  cut r 0 3 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_9_8s (r : Model) (b0 : q7006 r) : ¬Clash r.a r.g r.d 3 0 9 8 :=
  cut r 3 0 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut1_9_8_us (r : Model) (u : Fin 11) (b0 : q6665 r) : ¬Clash r.a r.g r.d 1 9 8 u :=
  cut r 1 9 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_8_us (r : Model) (u : Fin 11) (b0 : q6761 r) : ¬Clash r.a r.g r.d 3 9 8 u :=
  cut r 3 9 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_10_us (r : Model) (u : Fin 11) (b0 : q6719 r) : ¬Clash r.a r.g r.d 1 9 10 u :=
  cut r 1 9 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut3_9_10_us (r : Model) (u : Fin 11) (b0 : q6786 r) : ¬Clash r.a r.g r.d 3 9 10 u :=
  cut r 3 9 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_6_9s (r : Model) (b0 : q6963 r) : ¬Clash r.a r.g r.d 0 10 6 9 :=
  cut r 0 10 6 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_10_z_9s (r : Model) (z : Fin 11) (b0 : q6957 r) : ¬Clash r.a r.g r.d 6 10 z 9 :=
  cut r 6 10 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_10_7_9s (r : Model) (b0 : q7000 r) : ¬Clash r.a r.g r.d 0 10 7 9 :=
  cut r 0 10 7 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_2_6_10s (r : Model) (b0 : q6912 r) : ¬Clash r.a r.g r.d 0 2 6 10 :=
  cut r 0 2 6 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_0_10_6s (r : Model) (b0 : q6913 r) : ¬Clash r.a r.g r.d 2 0 10 6 :=
  cut r 2 0 10 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_6_10_us (r : Model) (u : Fin 11) (b0 : q6710 r) : ¬Clash r.a r.g r.d 2 6 10 u :=
  cut r 2 6 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_2_z_10s (r : Model) (z : Fin 11) (b0 : q6712 r) : ¬Clash r.a r.g r.d 6 2 z 10 :=
  cut r 6 2 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_3_5_10s (r : Model) (b0 : q6847 r) : ¬Clash r.a r.g r.d 0 3 5 10 :=
  cut r 0 3 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_0_10_5s (r : Model) (b0 : q6848 r) : ¬Clash r.a r.g r.d 3 0 10 5 :=
  cut r 3 0 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_7_10s (r : Model) (b0 : q6975 r) : ¬Clash r.a r.g r.d 0 3 7 10 :=
  cut r 0 3 7 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_0_10_7s (r : Model) (b0 : q6976 r) : ¬Clash r.a r.g r.d 3 0 10 7 :=
  cut r 3 0 10 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_8_10s (r : Model) (b0 : q7007 r) : ¬Clash r.a r.g r.d 0 3 8 10 :=
  cut r 0 3 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_0_10_8s (r : Model) (b0 : q7008 r) : ¬Clash r.a r.g r.d 3 0 10 8 :=
  cut r 3 0 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_9_10s (r : Model) (b0 : q7027 r) : ¬Clash r.a r.g r.d 0 3 9 10 :=
  cut r 0 3 9 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_0_10_9s (r : Model) (b0 : q7028 r) : ¬Clash r.a r.g r.d 3 0 10 9 :=
  cut r 3 0 10 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_6_8_10s (r : Model) (b0 : q7019 r) : ¬Clash r.a r.g r.d 0 6 8 10 :=
  cut r 0 6 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_0_10_8s (r : Model) (b0 : q7020 r) : ¬Clash r.a r.g r.d 6 0 10 8 :=
  cut r 6 0 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_10_7_us (r : Model) (u : Fin 11) (b0 : q6641 r) : ¬Clash r.a r.g r.d 2 10 7 u :=
  cut r 2 10 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_8_us (r : Model) (u : Fin 11) (b0 : q6762 r) : ¬Clash r.a r.g r.d 3 10 8 u :=
  cut r 3 10 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_8_6_10s (r : Model) (b0 : q6949 r) : ¬Clash r.a r.g r.d 0 8 6 10 :=
  cut r 0 8 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_10_8_us (r : Model) (u : Fin 11) (b0 : q6950 r) : ¬Clash r.a r.g r.d 6 10 8 u :=
  cut r 6 10 8 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_9_7_10s (r : Model) (b0 : q6998 r) : ¬Clash r.a r.g r.d 0 9 7 10 :=
  cut r 0 9 7 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_9_8_10s (r : Model) (b0 : q7023 r) : ¬Clash r.a r.g r.d 0 9 8 10 :=
  cut r 0 9 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_5_6s (r : Model) (b0 : q7071 r) : ¬Clash r.a r.g r.d 1 4 5 6 :=
  cut r 1 4 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_6_5s (r : Model) (b0 : q7072 r) : ¬Clash r.a r.g r.d 4 1 6 5 :=
  cut r 4 1 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_7_5s (r : Model) (b0 : q7039 r) : ¬Clash r.a r.g r.d 0 1 7 5 :=
  cut r 0 1 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_5_7s (r : Model) (b0 : q7040 r) : ¬Clash r.a r.g r.d 1 0 5 7 :=
  cut r 1 0 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_5_6s (r : Model) (b0 : q7073 r) : ¬Clash r.a r.g r.d 1 7 5 6 :=
  cut r 1 7 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_6_5s (r : Model) (b0 : q7037 r) : ¬Clash r.a r.g r.d 0 1 6 5 :=
  cut r 0 1 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_5_6s (r : Model) (b0 : q7038 r) : ¬Clash r.a r.g r.d 1 0 5 6 :=
  cut r 1 0 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_5_7s (r : Model) (b0 : q7083 r) : ¬Clash r.a r.g r.d 1 6 5 7 :=
  cut r 1 6 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_5_us (r : Model) (u : Fin 11) (b0 : q6567 r) : ¬Clash r.a r.g r.d 1 8 5 u :=
  cut r 1 8 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_5_8s (r : Model) (b0 : q7091 r) : ¬Clash r.a r.g r.d 1 4 5 8 :=
  cut r 1 4 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_5s (r : Model) (b0 : q7092 r) : ¬Clash r.a r.g r.d 4 1 8 5 :=
  cut r 4 1 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_5_8s (r : Model) (b0 : q7093 r) : ¬Clash r.a r.g r.d 1 6 5 8 :=
  cut r 1 6 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_9_5s (r : Model) (b0 : q7043 r) : ¬Clash r.a r.g r.d 0 1 9 5 :=
  cut r 0 1 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_5_9s (r : Model) (b0 : q7044 r) : ¬Clash r.a r.g r.d 1 0 5 9 :=
  cut r 1 0 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_5_8s (r : Model) (b0 : q7095 r) : ¬Clash r.a r.g r.d 1 9 5 8 :=
  cut r 1 9 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_5_9s (r : Model) (b0 : q7104 r) : ¬Clash r.a r.g r.d 1 7 5 9 :=
  cut r 1 7 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_8_5s (r : Model) (b0 : q7041 r) : ¬Clash r.a r.g r.d 0 1 8 5 :=
  cut r 0 1 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_5_8s (r : Model) (b0 : q7042 r) : ¬Clash r.a r.g r.d 1 0 5 8 :=
  cut r 1 0 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_5_9s (r : Model) (b0 : q7105 r) : ¬Clash r.a r.g r.d 1 8 5 9 :=
  cut r 1 8 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_5_10s (r : Model) (b0 : q7114 r) : ¬Clash r.a r.g r.d 1 7 5 10 :=
  cut r 1 7 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_2_8_5s (r : Model) (b0 : q6833 r) : ¬Clash r.a r.g r.d 0 2 8 5 :=
  cut r 0 2 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_5_8s (r : Model) (b0 : q6834 r) : ¬Clash r.a r.g r.d 2 0 5 8 :=
  cut r 2 0 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_9_5s (r : Model) (b0 : q6835 r) : ¬Clash r.a r.g r.d 0 2 9 5 :=
  cut r 0 2 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_5_9s (r : Model) (b0 : q6836 r) : ¬Clash r.a r.g r.d 2 0 5 9 :=
  cut r 2 0 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_10_5s (r : Model) (b0 : q6837 r) : ¬Clash r.a r.g r.d 0 2 10 5 :=
  cut r 0 2 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_0_5_10s (r : Model) (b0 : q6838 r) : ¬Clash r.a r.g r.d 2 0 5 10 :=
  cut r 2 0 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_5_6s (r : Model) (b0 : q7068 r) : ¬Clash r.a r.g r.d 2 1 5 6 :=
  cut r 2 1 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_6_5s (r : Model) (b0 : q7067 r) : ¬Clash r.a r.g r.d 1 2 6 5 :=
  cut r 1 2 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_5_6s (r : Model) (b0 : q7119 r) : ¬Clash r.a r.g r.d 2 4 5 6 :=
  cut r 2 4 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_6_5s (r : Model) (b0 : q7120 r) : ¬Clash r.a r.g r.d 4 2 6 5 :=
  cut r 4 2 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_5_7s (r : Model) (b0 : q7125 r) : ¬Clash r.a r.g r.d 2 3 5 7 :=
  cut r 2 3 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_7_5s (r : Model) (b0 : q7126 r) : ¬Clash r.a r.g r.d 3 2 7 5 :=
  cut r 3 2 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_5_7s (r : Model) (b0 : q7130 r) : ¬Clash r.a r.g r.d 2 8 5 7 :=
  cut r 2 8 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_5_9s (r : Model) (b0 : q7148 r) : ¬Clash r.a r.g r.d 2 10 5 9 :=
  cut r 2 10 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_3_6_5s (r : Model) (b0 : q6839 r) : ¬Clash r.a r.g r.d 0 3 6 5 :=
  cut r 0 3 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_5_6s (r : Model) (b0 : q6840 r) : ¬Clash r.a r.g r.d 3 0 5 6 :=
  cut r 3 0 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_7_5s (r : Model) (b0 : q6841 r) : ¬Clash r.a r.g r.d 0 3 7 5 :=
  cut r 0 3 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_5_7s (r : Model) (b0 : q6842 r) : ¬Clash r.a r.g r.d 3 0 5 7 :=
  cut r 3 0 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_4_5_6s (r : Model) (b0 : q7157 r) : ¬Clash r.a r.g r.d 3 4 5 6 :=
  cut r 3 4 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_6_5s (r : Model) (b0 : q7158 r) : ¬Clash r.a r.g r.d 4 3 6 5 :=
  cut r 4 3 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_5_6s (r : Model) (b0 : q7161 r) : ¬Clash r.a r.g r.d 3 9 5 6 :=
  cut r 3 9 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_5_6s (r : Model) (b0 : q7162 r) : ¬Clash r.a r.g r.d 3 10 5 6 :=
  cut r 3 10 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_5_7s (r : Model) (b0 : q7168 r) : ¬Clash r.a r.g r.d 3 10 5 7 :=
  cut r 3 10 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_4_5_8s (r : Model) (b0 : q7169 r) : ¬Clash r.a r.g r.d 3 4 5 8 :=
  cut r 3 4 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_8_5s (r : Model) (b0 : q7170 r) : ¬Clash r.a r.g r.d 4 3 8 5 :=
  cut r 4 3 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_5_8s (r : Model) (b0 : q7173 r) : ¬Clash r.a r.g r.d 3 9 5 8 :=
  cut r 3 9 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_5_8s (r : Model) (b0 : q7174 r) : ¬Clash r.a r.g r.d 3 10 5 8 :=
  cut r 3 10 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_6_5_9s (r : Model) (b0 : q7177 r) : ¬Clash r.a r.g r.d 3 6 5 9 :=
  cut r 3 6 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_5_9s (r : Model) (b0 : q7180 r) : ¬Clash r.a r.g r.d 3 10 5 9 :=
  cut r 3 10 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_4_8_5s (r : Model) (b0 : q6853 r) : ¬Clash r.a r.g r.d 0 4 8 5 :=
  cut r 0 4 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_5_8s (r : Model) (b0 : q6854 r) : ¬Clash r.a r.g r.d 4 0 5 8 :=
  cut r 4 0 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_4_10_5s (r : Model) (b0 : q6857 r) : ¬Clash r.a r.g r.d 0 4 10 5 :=
  cut r 0 4 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_0_5_10s (r : Model) (b0 : q6858 r) : ¬Clash r.a r.g r.d 4 0 5 10 :=
  cut r 4 0 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_10_5_us (r : Model) (u : Fin 11) (b0 : q6791 r) : ¬Clash r.a r.g r.d 4 10 5 u :=
  cut r 4 10 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_1_5_6s (r : Model) (b0 : q7072 r) : ¬Clash r.a r.g r.d 4 1 5 6 :=
  cut r 4 1 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_6_5s (r : Model) (b0 : q7071 r) : ¬Clash r.a r.g r.d 1 4 6 5 :=
  cut r 1 4 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_5_6s (r : Model) (b0 : q7120 r) : ¬Clash r.a r.g r.d 4 2 5 6 :=
  cut r 4 2 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_6_5s (r : Model) (b0 : q7119 r) : ¬Clash r.a r.g r.d 2 4 6 5 :=
  cut r 2 4 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_5_6s (r : Model) (b0 : q7187 r) : ¬Clash r.a r.g r.d 4 7 5 6 :=
  cut r 4 7 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_5_6s (r : Model) (b0 : q7188 r) : ¬Clash r.a r.g r.d 4 8 5 6 :=
  cut r 4 8 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_9_5_6s (r : Model) (b0 : q7189 r) : ¬Clash r.a r.g r.d 4 9 5 6 :=
  cut r 4 9 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_10_5_6s (r : Model) (b0 : q7190 r) : ¬Clash r.a r.g r.d 4 10 5 6 :=
  cut r 4 10 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_2_5_7s (r : Model) (b0 : q7128 r) : ¬Clash r.a r.g r.d 4 2 5 7 :=
  cut r 4 2 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_7_5s (r : Model) (b0 : q7127 r) : ¬Clash r.a r.g r.d 2 4 7 5 :=
  cut r 2 4 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_5_7s (r : Model) (b0 : q7191 r) : ¬Clash r.a r.g r.d 4 6 5 7 :=
  cut r 4 6 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_5_7s (r : Model) (b0 : q7192 r) : ¬Clash r.a r.g r.d 4 8 5 7 :=
  cut r 4 8 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_10_5_7s (r : Model) (b0 : q7194 r) : ¬Clash r.a r.g r.d 4 10 5 7 :=
  cut r 4 10 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_2_5_8s (r : Model) (b0 : q7136 r) : ¬Clash r.a r.g r.d 4 2 5 8 :=
  cut r 4 2 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_8_5s (r : Model) (b0 : q7135 r) : ¬Clash r.a r.g r.d 2 4 8 5 :=
  cut r 2 4 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
