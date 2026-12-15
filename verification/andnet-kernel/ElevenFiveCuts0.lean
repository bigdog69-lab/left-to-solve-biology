import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut0_1_8_up (r : Model) (u : Fin 11) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q254 r) (b4 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 8 u :=
  cut r 0 1 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_8_up (r : Model) (u : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 8 u :=
  cut r 0 2 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1081 r) (b3 : ¬q1084 r) (b4 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 z u :=
  cut r 0 8 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q48 r) (b4 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 z 8 :=
  cut r 1 0 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q407 r) (b4 : ¬q408 r) (b5 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 z u :=
  cut r 1 2 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1092 r) (b1 : ¬q1093 r) (b2 : ¬q1094 r) (b3 : ¬q1095 r) (b4 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 z u :=
  cut r 1 8 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 z 8 :=
  cut r 2 0 z 8
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q272 r) (b4 : ¬q273 r) (b5 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 z u :=
  cut r 2 1 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1103 r) (b3 : ¬q1104 r) (b4 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 z u :=
  cut r 2 8 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_0_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q212 r) (b1 : ¬q214 r) : ¬Clash r.a r.g r.d 8 0 z u :=
  cut r 8 0 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut8_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q353 r) (b1 : ¬q354 r) : ¬Clash r.a r.g r.d 8 1 z u :=
  cut r 8 1 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q488 r) (b1 : ¬q489 r) : ¬Clash r.a r.g r.d 8 2 z u :=
  cut r 8 2 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_9_up (r : Model) (u : Fin 11) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q251 r) (b4 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 9 u :=
  cut r 0 1 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_9_up (r : Model) (u : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q389 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 9 u :=
  cut r 0 2 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1155 r) (b2 : ¬q1157 r) (b3 : ¬q1159 r) (b4 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 z u :=
  cut r 0 9 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q43 r) (b4 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 z 9 :=
  cut r 1 0 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1165 r) (b1 : ¬q1166 r) (b2 : ¬q1167 r) (b3 : ¬q1168 r) (b4 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 z u :=
  cut r 1 9 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q78 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 z 9 :=
  cut r 2 0 z 9
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1174 r) (b3 : ¬q1175 r) (b4 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 z u :=
  cut r 2 9 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_0_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q225 r) : ¬Clash r.a r.g r.d 9 0 z u :=
  cut r 9 0 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut9_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q363 r) : ¬Clash r.a r.g r.d 9 1 z u :=
  cut r 9 1 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q498 r) : ¬Clash r.a r.g r.d 9 2 z u :=
  cut r 9 2 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_10_up (r : Model) (u : Fin 11) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q251 r) (b4 : ¬q254 r) : ¬Clash r.a r.g r.d 0 1 10 u :=
  cut r 0 1 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_10_up (r : Model) (u : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q389 r) (b4 : ¬q392 r) : ¬Clash r.a r.g r.d 0 2 10 u :=
  cut r 0 2 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1215 r) (b3 : ¬q1217 r) (b4 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 z u :=
  cut r 0 10 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q43 r) (b4 : ¬q48 r) : ¬Clash r.a r.g r.d 1 0 z 10 :=
  cut r 1 0 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1223 r) (b3 : ¬q1224 r) (b4 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 z u :=
  cut r 1 10 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q78 r) (b4 : ¬q80 r) : ¬Clash r.a r.g r.d 2 0 z 10 :=
  cut r 2 0 z 10
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1229 r) (b3 : ¬q1230 r) (b4 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 z u :=
  cut r 2 10 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_0_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 0 z u :=
  cut r 10 0 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut10_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 1 z u :=
  cut r 10 1 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut10_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 2 z u :=
  cut r 10 2 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_1_7_up (r : Model) (u : Fin 11) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q251 r) (b3 : ¬q254 r) (b4 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 7 u :=
  cut r 0 1 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_7_up (r : Model) (u : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q524 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 7 u :=
  cut r 0 3 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q992 r) (b3 : ¬q995 r) (b4 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 z u :=
  cut r 0 7 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_z_7p (r : Model) (z : Fin 11) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q43 r) (b3 : ¬q48 r) (b4 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 z 7 :=
  cut r 1 0 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q542 r) (b4 : ¬q543 r) (b5 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 z u :=
  cut r 1 3 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1006 r) (b3 : ¬q1007 r) (b4 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 z u :=
  cut r 1 7 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_z_7p (r : Model) (z : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q107 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 z 7 :=
  cut r 3 0 z 7
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q289 r) (b4 : ¬q290 r) (b5 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 z u :=
  cut r 3 1 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1026 r) (b3 : ¬q1027 r) (b4 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 z u :=
  cut r 3 7 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_0_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q196 r) (b1 : ¬q198 r) (b2 : ¬q200 r) : ¬Clash r.a r.g r.d 7 0 z u :=
  cut r 7 0 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut7_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q342 r) (b1 : ¬q343 r) (b2 : ¬q344 r) : ¬Clash r.a r.g r.d 7 1 z u :=
  cut r 7 1 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q609 r) (b1 : ¬q610 r) (b2 : ¬q611 r) : ¬Clash r.a r.g r.d 7 3 z u :=
  cut r 7 3 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_8_up (r : Model) (u : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 8 u :=
  cut r 0 3 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 z 8 :=
  cut r 3 0 z 8
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) (b3 : ¬q1113 r) (b4 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 z u :=
  cut r 3 8 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q620 r) (b1 : ¬q621 r) : ¬Clash r.a r.g r.d 8 3 z u :=
  cut r 8 3 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_9_up (r : Model) (u : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q524 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 9 u :=
  cut r 0 3 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q107 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 z 9 :=
  cut r 3 0 z 9
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1181 r) (b3 : ¬q1182 r) (b4 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 z u :=
  cut r 3 9 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q630 r) : ¬Clash r.a r.g r.d 9 3 z u :=
  cut r 9 3 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_10_up (r : Model) (u : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q524 r) (b4 : ¬q527 r) : ¬Clash r.a r.g r.d 0 3 10 u :=
  cut r 0 3 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q107 r) (b4 : ¬q109 r) : ¬Clash r.a r.g r.d 3 0 z 10 :=
  cut r 3 0 z 10
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1235 r) (b3 : ¬q1236 r) (b4 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 z u :=
  cut r 3 10 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 3 z u :=
  cut r 10 3 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_4_8_up (r : Model) (u : Fin 11) (b0 : ¬q647 r) (b1 : ¬q650 r) (b2 : ¬q653 r) (b3 : ¬q659 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 8 u :=
  cut r 0 4 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q674 r) (b4 : ¬q675 r) (b5 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 z u :=
  cut r 1 4 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q130 r) (b1 : ¬q132 r) (b2 : ¬q134 r) (b3 : ¬q138 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 z 8 :=
  cut r 4 0 z 8
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q306 r) (b4 : ¬q307 r) (b5 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 z u :=
  cut r 4 1 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1119 r) (b1 : ¬q1120 r) (b2 : ¬q1121 r) (b3 : ¬q1122 r) (b4 : ¬q1123 r) : ¬Clash r.a r.g r.d 4 8 z u :=
  cut r 4 8 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_4_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q749 r) (b1 : ¬q750 r) : ¬Clash r.a r.g r.d 8 4 z u :=
  cut r 8 4 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q647 r) (b1 : ¬q650 r) (b2 : ¬q653 r) (b3 : ¬q656 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 9 u :=
  cut r 0 4 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q130 r) (b1 : ¬q132 r) (b2 : ¬q134 r) (b3 : ¬q136 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 z 9 :=
  cut r 4 0 z 9
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1186 r) (b1 : ¬q1187 r) (b2 : ¬q1188 r) (b3 : ¬q1189 r) (b4 : ¬q1190 r) : ¬Clash r.a r.g r.d 4 9 z u :=
  cut r 4 9 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_4_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q759 r) : ¬Clash r.a r.g r.d 9 4 z u :=
  cut r 9 4 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q647 r) (b1 : ¬q650 r) (b2 : ¬q653 r) (b3 : ¬q656 r) (b4 : ¬q659 r) : ¬Clash r.a r.g r.d 0 4 10 u :=
  cut r 0 4 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q130 r) (b1 : ¬q132 r) (b2 : ¬q134 r) (b3 : ¬q136 r) (b4 : ¬q138 r) : ¬Clash r.a r.g r.d 4 0 z 10 :=
  cut r 4 0 z 10
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1239 r) (b1 : ¬q1240 r) (b2 : ¬q1241 r) (b3 : ¬q1242 r) (b4 : ¬q1243 r) : ¬Clash r.a r.g r.d 4 10 z u :=
  cut r 4 10 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_4_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 4 z u :=
  cut r 10 4 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_5_8_up (r : Model) (u : Fin 11) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q784 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 8 u :=
  cut r 0 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1079 r) (b1 : ¬q1081 r) (b2 : ¬q1084 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 z 5 :=
  cut r 0 8 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q797 r) (b3 : ¬q798 r) (b4 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 z u :=
  cut r 1 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1093 r) (b1 : ¬q1094 r) (b2 : ¬q1095 r) (b3 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 z 5 :=
  cut r 1 8 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q161 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 z 8 :=
  cut r 5 0 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut5_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q319 r) (b3 : ¬q320 r) (b4 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 z u :=
  cut r 5 1 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1128 r) (b1 : ¬q1129 r) (b2 : ¬q1130 r) (b3 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 z u :=
  cut r 5 8 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q864 r) (b1 : ¬q865 r) : ¬Clash r.a r.g r.d 8 5 z u :=
  cut r 8 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q781 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 9 u :=
  cut r 0 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1155 r) (b1 : ¬q1157 r) (b2 : ¬q1159 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 z 5 :=
  cut r 0 9 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1166 r) (b1 : ¬q1167 r) (b2 : ¬q1168 r) (b3 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 z 5 :=
  cut r 1 9 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q159 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 z 9 :=
  cut r 5 0 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut5_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1193 r) (b1 : ¬q1194 r) (b2 : ¬q1195 r) (b3 : ¬q1196 r) : ¬Clash r.a r.g r.d 5 9 z u :=
  cut r 5 9 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q873 r) : ¬Clash r.a r.g r.d 9 5 z u :=
  cut r 9 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q781 r) (b3 : ¬q784 r) : ¬Clash r.a r.g r.d 0 5 10 u :=
  cut r 0 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1213 r) (b1 : ¬q1215 r) (b2 : ¬q1217 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 z 5 :=
  cut r 0 10 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1222 r) (b1 : ¬q1223 r) (b2 : ¬q1224 r) (b3 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 z 5 :=
  cut r 1 10 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q159 r) (b3 : ¬q161 r) : ¬Clash r.a r.g r.d 5 0 z 10 :=
  cut r 5 0 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1245 r) (b1 : ¬q1246 r) (b2 : ¬q1247 r) (b3 : ¬q1248 r) : ¬Clash r.a r.g r.d 5 10 z u :=
  cut r 5 10 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 5 z u :=
  cut r 10 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_6_8_up (r : Model) (u : Fin 11) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q895 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 8 u :=
  cut r 0 6 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1081 r) (b2 : ¬q1084 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 z 6 :=
  cut r 0 8 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q907 r) (b3 : ¬q908 r) (b4 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 z u :=
  cut r 1 6 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1092 r) (b1 : ¬q1094 r) (b2 : ¬q1095 r) (b3 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 z 6 :=
  cut r 1 8 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q177 r) (b1 : ¬q181 r) (b2 : ¬q183 r) : ¬Clash r.a r.g r.d 6 0 z 8 :=
  cut r 6 0 z 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut6_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q330 r) (b1 : ¬q331 r) (b2 : ¬q332 r) (b3 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 z u :=
  cut r 6 1 z u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1136 r) (b1 : ¬q1137 r) (b2 : ¬q1138 r) : ¬Clash r.a r.g r.d 6 8 z u :=
  cut r 6 8 z u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_6_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q968 r) (b1 : ¬q969 r) : ¬Clash r.a r.g r.d 8 6 z u :=
  cut r 8 6 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_9_up (r : Model) (u : Fin 11) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q892 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 9 u :=
  cut r 0 6 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1157 r) (b2 : ¬q1159 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 z 6 :=
  cut r 0 9 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1165 r) (b1 : ¬q1167 r) (b2 : ¬q1168 r) (b3 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 z 6 :=
  cut r 1 9 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q177 r) (b1 : ¬q179 r) (b2 : ¬q183 r) : ¬Clash r.a r.g r.d 6 0 z 9 :=
  cut r 6 0 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut6_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1199 r) (b1 : ¬q1200 r) (b2 : ¬q1201 r) : ¬Clash r.a r.g r.d 6 9 z u :=
  cut r 6 9 z u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_6_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q976 r) : ¬Clash r.a r.g r.d 9 6 z u :=
  cut r 9 6 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q892 r) (b3 : ¬q895 r) : ¬Clash r.a r.g r.d 0 6 10 u :=
  cut r 0 6 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1215 r) (b2 : ¬q1217 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 z 6 :=
  cut r 0 10 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1221 r) (b1 : ¬q1223 r) (b2 : ¬q1224 r) (b3 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 z 6 :=
  cut r 1 10 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q177 r) (b1 : ¬q179 r) (b2 : ¬q181 r) : ¬Clash r.a r.g r.d 6 0 z 10 :=
  cut r 6 0 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1250 r) (b1 : ¬q1251 r) (b2 : ¬q1252 r) : ¬Clash r.a r.g r.d 6 10 z u :=
  cut r 6 10 z u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_6_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 6 z u :=
  cut r 10 6 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_7_8_up (r : Model) (u : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q995 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 8 u :=
  cut r 0 7 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1084 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 z 7 :=
  cut r 0 8 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1092 r) (b1 : ¬q1093 r) (b2 : ¬q1095 r) (b3 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 z 7 :=
  cut r 1 8 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_0_z_8p (r : Model) (z : Fin 11) (b0 : ¬q198 r) (b1 : ¬q200 r) : ¬Clash r.a r.g r.d 7 0 z 8 :=
  cut r 7 0 z 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut7_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1143 r) (b1 : ¬q1144 r) : ¬Clash r.a r.g r.d 7 8 z u :=
  cut r 7 8 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1061 r) (b1 : ¬q1062 r) : ¬Clash r.a r.g r.d 8 7 z u :=
  cut r 8 7 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q992 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 9 u :=
  cut r 0 7 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1155 r) (b2 : ¬q1159 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 z 7 :=
  cut r 0 9 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1165 r) (b1 : ¬q1166 r) (b2 : ¬q1168 r) (b3 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 z 7 :=
  cut r 1 9 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q196 r) (b1 : ¬q200 r) : ¬Clash r.a r.g r.d 7 0 z 9 :=
  cut r 7 0 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut7_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1204 r) (b1 : ¬q1205 r) : ¬Clash r.a r.g r.d 7 9 z u :=
  cut r 7 9 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1068 r) : ¬Clash r.a r.g r.d 9 7 z u :=
  cut r 9 7 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q992 r) (b3 : ¬q995 r) : ¬Clash r.a r.g r.d 0 7 10 u :=
  cut r 0 7 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1217 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 z 7 :=
  cut r 0 10 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1224 r) (b3 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 z 7 :=
  cut r 1 10 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut7_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q196 r) (b1 : ¬q198 r) : ¬Clash r.a r.g r.d 7 0 z 10 :=
  cut r 7 0 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1254 r) (b1 : ¬q1255 r) : ¬Clash r.a r.g r.d 7 10 z u :=
  cut r 7 10 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 7 z u :=
  cut r 10 7 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1081 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 9 u :=
  cut r 0 8 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1155 r) (b2 : ¬q1157 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 z 8 :=
  cut r 0 9 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1165 r) (b1 : ¬q1166 r) (b2 : ¬q1167 r) (b3 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 z 8 :=
  cut r 1 9 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_0_z_9p (r : Model) (z : Fin 11) (b0 : ¬q214 r) : ¬Clash r.a r.g r.d 8 0 z 9 :=
  cut r 8 0 z 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut8_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1208 r) : ¬Clash r.a r.g r.d 8 9 z u :=
  cut r 8 9 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut9_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1148 r) : ¬Clash r.a r.g r.d 9 8 z u :=
  cut r 9 8 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1081 r) (b3 : ¬q1084 r) : ¬Clash r.a r.g r.d 0 8 10 u :=
  cut r 0 8 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1215 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 z 8 :=
  cut r 0 10 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1223 r) (b3 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 z 8 :=
  cut r 1 10 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut8_0_z_10p (r : Model) (z : Fin 11) (b0 : ¬q212 r) : ¬Clash r.a r.g r.d 8 0 z 10 :=
  cut r 8 0 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1257 r) : ¬Clash r.a r.g r.d 8 10 z u :=
  cut r 8 10 z u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_8_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 8 z u :=
  cut r 10 8 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 9 10 (by decide) hz)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1155 r) (b2 : ¬q1157 r) (b3 : ¬q1159 r) : ¬Clash r.a r.g r.d 0 9 10 u :=
  cut r 0 9 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut0_10_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1215 r) (b3 : ¬q1217 r) : ¬Clash r.a r.g r.d 0 10 z 9 :=
  cut r 0 10 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1223 r) (b3 : ¬q1224 r) : ¬Clash r.a r.g r.d 1 10 z 9 :=
  cut r 1 10 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut9_0_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 0 z 10 :=
  cut r 9 0 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut9_10_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 9 10 z u :=
  cut r 9 10 z u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut10_9_z_up (r : Model) (z : Fin 11) (u : Fin 11) : ¬Clash r.a r.g r.d 10 9 z u :=
  cut r 10 9 z u
    (fun _ _ hz _ => nos r 5 10 (by decide) hz)
    (fun _ _ hz _ => nos r 6 10 (by decide) hz)
    (fun _ _ hz _ => nos r 7 10 (by decide) hz)
    (fun _ _ hz _ => nos r 8 10 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 10 10 (by decide) hz)

theorem cut0_2_7_up (r : Model) (u : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q389 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 7 u :=
  cut r 0 2 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_z_7p (r : Model) (z : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q78 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 z 7 :=
  cut r 2 0 z 7
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1016 r) (b3 : ¬q1017 r) (b4 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 z u :=
  cut r 2 7 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q477 r) (b1 : ¬q478 r) (b2 : ¬q479 r) : ¬Clash r.a r.g r.d 7 2 z u :=
  cut r 7 2 z u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) (b4 : ¬q557 r) (b5 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 z u :=
  cut r 2 3 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) (b4 : ¬q425 r) (b5 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 z u :=
  cut r 3 2 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q688 r) (b4 : ¬q689 r) (b5 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 z u :=
  cut r 2 4 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q441 r) (b4 : ¬q442 r) (b5 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 z u :=
  cut r 4 2 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) (b3 : ¬q810 r) (b4 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 z u :=
  cut r 2 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1102 r) (b1 : ¬q1103 r) (b2 : ¬q1104 r) (b3 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 z 5 :=
  cut r 2 8 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) (b3 : ¬q455 r) (b4 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 z u :=
  cut r 5 2 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1173 r) (b1 : ¬q1174 r) (b2 : ¬q1175 r) (b3 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 z 5 :=
  cut r 2 9 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1228 r) (b1 : ¬q1229 r) (b2 : ¬q1230 r) (b3 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 z 5 :=
  cut r 2 10 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_6_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q918 r) (b3 : ¬q919 r) (b4 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 z u :=
  cut r 2 6 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1101 r) (b1 : ¬q1103 r) (b2 : ¬q1104 r) (b3 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 z 6 :=
  cut r 2 8 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q465 r) (b1 : ¬q466 r) (b2 : ¬q467 r) (b3 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 z u :=
  cut r 6 2 z u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1172 r) (b1 : ¬q1174 r) (b2 : ¬q1175 r) (b3 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 z 6 :=
  cut r 2 9 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1227 r) (b1 : ¬q1229 r) (b2 : ¬q1230 r) (b3 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 z 6 :=
  cut r 2 10 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_8_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1104 r) (b3 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 z 7 :=
  cut r 2 8 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1175 r) (b3 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 z 7 :=
  cut r 2 9 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1230 r) (b3 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 z 7 :=
  cut r 2 10 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_9_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1174 r) (b3 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 z 8 :=
  cut r 2 9 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1229 r) (b3 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 z 8 :=
  cut r 2 10 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1229 r) (b3 : ¬q1230 r) : ¬Clash r.a r.g r.d 2 10 z 9 :=
  cut r 2 10 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_4_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q702 r) (b4 : ¬q703 r) (b5 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 z u :=
  cut r 3 4 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q573 r) (b4 : ¬q574 r) (b5 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 z u :=
  cut r 4 3 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_7_up (r : Model) (u : Fin 11) (b0 : ¬q775 r) (b1 : ¬q781 r) (b2 : ¬q784 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 7 u :=
  cut r 0 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_z_5p (r : Model) (z : Fin 11) (b0 : ¬q989 r) (b1 : ¬q992 r) (b2 : ¬q995 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 z 5 :=
  cut r 0 7 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) (b3 : ¬q822 r) (b4 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 z u :=
  cut r 3 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1025 r) (b1 : ¬q1026 r) (b2 : ¬q1027 r) (b3 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 z 5 :=
  cut r 3 7 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_z_7p (r : Model) (z : Fin 11) (b0 : ¬q155 r) (b1 : ¬q159 r) (b2 : ¬q161 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 z 7 :=
  cut r 5 0 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut5_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) (b3 : ¬q587 r) (b4 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 z u :=
  cut r 5 3 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q1044 r) (b1 : ¬q1045 r) (b2 : ¬q1046 r) (b3 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 z u :=
  cut r 5 7 z u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q854 r) (b1 : ¬q855 r) (b2 : ¬q856 r) : ¬Clash r.a r.g r.d 7 5 z u :=
  cut r 7 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1111 r) (b1 : ¬q1112 r) (b2 : ¬q1113 r) (b3 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 z 5 :=
  cut r 3 8 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1180 r) (b1 : ¬q1181 r) (b2 : ¬q1182 r) (b3 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 z 5 :=
  cut r 3 9 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_z_5p (r : Model) (z : Fin 11) (b0 : ¬q1234 r) (b1 : ¬q1235 r) (b2 : ¬q1236 r) (b3 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 z 5 :=
  cut r 3 10 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_6_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q929 r) (b3 : ¬q930 r) (b4 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 z u :=
  cut r 3 6 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1112 r) (b2 : ¬q1113 r) (b3 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 z 6 :=
  cut r 3 8 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q597 r) (b1 : ¬q598 r) (b2 : ¬q599 r) (b3 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 z u :=
  cut r 6 3 z u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1179 r) (b1 : ¬q1181 r) (b2 : ¬q1182 r) (b3 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 z 6 :=
  cut r 3 9 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1233 r) (b1 : ¬q1235 r) (b2 : ¬q1236 r) (b3 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 z 6 :=
  cut r 3 10 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_8_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1113 r) (b3 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 z 7 :=
  cut r 3 8 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1182 r) (b3 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 z 7 :=
  cut r 3 9 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_z_7p (r : Model) (z : Fin 11) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1236 r) (b3 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 z 7 :=
  cut r 3 10 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_9_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1181 r) (b3 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 z 8 :=
  cut r 3 9 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1235 r) (b3 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 z 8 :=
  cut r 3 10 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1235 r) (b3 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 z 9 :=
  cut r 3 10 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_4_6_up (r : Model) (u : Fin 11) (b0 : ¬q647 r) (b1 : ¬q653 r) (b2 : ¬q656 r) (b3 : ¬q659 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 6 u :=
  cut r 0 4 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_6_up (r : Model) (u : Fin 11) (b0 : ¬q778 r) (b1 : ¬q781 r) (b2 : ¬q784 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 6 u :=
  cut r 0 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_z_5p (r : Model) (z : Fin 11) (b0 : ¬q889 r) (b1 : ¬q892 r) (b2 : ¬q895 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 z 5 :=
  cut r 0 6 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_z_6p (r : Model) (z : Fin 11) (b0 : ¬q130 r) (b1 : ¬q134 r) (b2 : ¬q136 r) (b3 : ¬q138 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 z 6 :=
  cut r 4 0 z 6
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_5_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q833 r) (b3 : ¬q834 r) (b4 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 z u :=
  cut r 4 5 z u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_5p (r : Model) (z : Fin 11) (b0 : ¬q939 r) (b1 : ¬q940 r) (b2 : ¬q941 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 z 5 :=
  cut r 4 6 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
