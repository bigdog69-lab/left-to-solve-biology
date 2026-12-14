import FourCycles.StarCycles
/-!
# Four-source weak focus

The canonical coordinates are u = y − 1, w = 4(x − 1) − 5(y − 1).
The equilibrium stays fixed at the origin with eigenvalues T ± i/5.
-/
namespace Chemical.Four

noncomputable def canonical (C F T : ℝ) : FourCycles.Field :=
  ⟨⟨F/16 + 5*T/4,F/8 + T/4 + 1/4,F/16 + 1/20,T,1/5,0⟩,
   ⟨C/4 - 5*F/16 - 1/4,C/2 - 5*F/8 + 5*T/4 - 1/20,C/4 - 5*F/16 + T/4,-1/5,T,0⟩⟩

end Chemical.Four
