import Statements.«planar-two-nest-minimum»
import Round15

/-!
Local integration test. The proposed statement is compiled first.
The separate proof package requires approval as a dependency.
-/
theorem Bio.planar_two_nest_minimum.proof :
    type_of% @_root_.Bio.planar_two_nest_minimum.statement :=
  PlanarOrderTwo.completeClassification_solved

example : type_of% @_root_.Bio.planar_two_nest_minimum.statement :=
    @_root_.Bio.planar_two_nest_minimum.proof

#print axioms Bio.planar_two_nest_minimum.proof
