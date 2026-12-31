import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem continuous_realEval (w : InfinitePlace F) : Continuous (evR (S0 := S0) w) := (continuous_apply w).comp continuous_fst
theorem continuous_finiteEval (v : S0) : Continuous (evS v) := (continuous_apply v).comp continuous_snd
theorem semilocal_matrix_ext {ι : Type} {g h : Matrix ι ι (RR F S0)} (e : ∀ w, g.map (evR w) = h.map (evR w))
    (e' : ∀ v, g.map (evS v) = h.map (evS v)) : g = h := Matrix.ext fun i j =>
  Prod.ext (funext fun w => congrFun (congrFun (e w) i) j) (funext fun v => congrFun (congrFun (e' v) i) j)
def ofR (g : SAdicSymplecticGroup F S0 n) : Sp n (RR F S0) := ⟨Matrix.of fun i j => (fun w => (g.1 w).val i j, fun v => (g.2 v).val i j), by
  rw [SymplecticGroup.mem_iff]
  refine semilocal_matrix_ext (fun w => ?_) fun v => ?_
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J]
    exact SymplecticGroup.mem_iff.1 (g.1 w).2
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J]
    exact SymplecticGroup.mem_iff.1 (g.2 v).2⟩
def toR : Sp n (RR F S0) ≃ₜ* SAdicSymplecticGroup F S0 n where
  toFun g := (fun w => spMap (evR w) g, fun v => spMap (evS v) g)
  invFun := ofR
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := Prod.ext (funext fun _ => spMap_mul _ g h) (funext fun _ => spMap_mul _ g h)
  continuous_toFun := (continuous_pi fun w => spMap_cont (continuous_realEval w)).prodMk
    (continuous_pi fun v => spMap_cont (continuous_finiteEval v))
  continuous_invFun := continuous_symplectic_of_entries fun i j => (continuous_pi fun w => (continuous_symplectic_entry i j).comp
    ((continuous_apply w).comp continuous_fst)).prodMk (continuous_pi fun v => (continuous_symplectic_entry i j).comp
    ((continuous_apply v).comp continuous_snd))
end SymplecticTransfer.E5
