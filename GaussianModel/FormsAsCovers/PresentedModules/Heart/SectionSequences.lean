import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureSheaf
import GaussianModel.FormsAsCovers.NearClass.InverseImage.ProductValues

noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits Filter Topology Function Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset FormsAsCovers.Tests
open scoped ENNReal NNReal

variable {P ι : Type} {Y : Space P} {d : ℕ}

variable (Y ι) in
def _root_.FormsAsCovers.Tests.Space.family : Space (ι × P) where
  Convex := {
    carrier := {U | ∀ i, curry U i ∈ Y.Convex}
    zero_mem' _ := Y.Convex.zero_mem
    add_mem' h k i := Y.Convex.add_mem (h i) (k i)
    smul_mem' c _ h i := Y.Convex.smul_mem c.2 (h i) }
  sup_mem h k i := Y.sup_mem (h i) (k i)

def _root_.FormsAsCovers.Tests.Filtration.family {A : ι → Type} [∀ i, Ring (A i)] (F : ∀ i, Filtration Y d (A i)) : Filtration (Y.family ι) d (∀ i, A i) :=
  let cen (x : ∀ i, Subring.center (A i)) : Subring.center (∀ i, A i) :=
    ⟨(x ·), Subring.mem_center_iff.2 fun s => funext fun i => Subring.mem_center_iff.1 (x i).2 (s i)⟩
  { sec D := .pi .univ fun i => (F i).sec (curry D i)
    one h i _ := (F i).one fun _ => h _
    mul h k i m := (F i).mul (h i m) (k i m)
    X := cen fun i => (F i).X
    mem i _ := (F i).mem
    IsChart L y := ∃ x : ∀ i, Fin (d + 1) → Subring.center (A i), (∀ i, (F i).IsChart (curry L i) (x i)) ∧ y = fun j => cen (x · j)
    params h := by
      choose x ch m ex using fun i => (F i).params (h i)
      have ev i (c : _ → ∀ i, A i) S : Koszul.d (fun j => cen (x · j)) c S i = Koszul.d (x i) (c · i) S := map_koszul (Pi.evalAddMonoidHom A i) (fun _ _ => rfl) c S
      refine ⟨fun j => cen (x · j), ⟨x, ch, rfl⟩, fun j i _ => m i j, fun Q q c e mc me z => ?_⟩
      choose b f mb mf w using fun i => ex i _ (q i) (c · i) (e · i) (mc · i trivial) (me · i trivial) (funext fun S => (ev i c S).symm.trans congr($z S i))
      exact ⟨fun S => (b · S), fun S => (f · S), fun S i _ => mb i S, fun S i _ => mf i S, funext₂ fun S i => (congrArg (· + _) (ev i _ S)).trans (congrFun (w i) S)⟩
    skoda u v m := by
      choose a ma b mb f mf e using fun i => (F i).skoda (u i) (v i) (m i trivial)
      exact ⟨a, fun i _ => ma i, b, fun i _ => mb i, f, fun i _ => mf i, funext e⟩ }

variable {A Λ M : Type} [Ring A] {F : Filtration Y d A} [Ring Λ] [Algebra ℚ Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  (W : F.Mod Λ M) (ℓ : QuaternionForms.Gauge Λ)

def length (D : P → ℝ) : ℝ≥0∞ := ℓ (W.N D) ((W.N D).map (DistribSMul.toLinearMap Λ M F.X.1))

end FormsAsCovers.Language
