import GaussianModel.Foundations.Lines.PolynomialModel.TensorPower
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import GaussianModel.Foundations.Laurent.Limits.UltrapowerScalars

noncomputable section
namespace GaussianFoundations.Laurent.Example
open Function Filter Topology Lin.Sub
open Lines.Example (Local exists_local mod)
variable (K : Type) [Field K]

abbrev FiniteSiteMatrices := Op (Lines.Example.lin K Bool)

variable {K} (S : Finset Site)

theorem exists_onSites (m : Module.End K ((S → Bool) → K)) :
    ∃ x : FiniteSiteMatrices K, Lies S x ∧ ∀ f η, x f η = m (fun σ => f (updateFinset η S σ)) (S.restrict η) := by
  let a : Module.End K ((Site → Bool) → K) := .pi fun η => .proj (S.restrict η) ∘ₗ m ∘ₗ .funLeft K K (updateFinset η S)
  have k (f : (Site → Bool) → K) ω η : a (fun ξ => f (S.piecewise ξ ω)) η = a f (S.piecewise η ω) :=
    congrArg₂ (m ·) (funext fun σ => congrArg f (by ext; simp +contextual [Finset.piecewise, updateFinset]; grind)) (by ext; simp)
  have l : Local S (LinearMap.eqLocus (a ∘ₗ .proj (.inl ())) (.proj (Sum.inr ()))) := fun v =>
    ⟨fun h ω => funext fun η => (k ..).trans (congrFun h _), fun h => funext fun η => by
      simpa [Finset.piecewise_same] using (k (v (.inl ())) η η).symm.trans (congrFun (h η) η)⟩
  have r v w : l.sub.Rel v w ↔ a (v ()) = w () := .rfl
  let x : FiniteSiteMatrices K := ⟨a.toAddMonoidHom, l.sub, fun v w => (r v w).trans (unit_fun_eq (v := a ∘ v)).symm⟩
  have e : x.graph = l.sub := rel_ext fun _ _ => Op.rel_graph
  exact ⟨x, Op.lies_iff.2 (e ▸ Local.on l), fun _ _ => rfl⟩

def onSites : Module.End K ((S → Bool) → K) →+* FiniteSiteMatrices K :=
  have e m := (exists_onSites (K := K) S m).choose_spec.2
  .mk' ⟨⟨fun m => (exists_onSites S m).choose, Op.ext fun _ => funext fun _ => (e ..).trans (by simp [updateFinset_restrict]; rfl)⟩,
    fun _ _ => Op.ext fun _ => funext fun _ => by rw [Op.mul_apply]; simp only [e]; simp [restrict_updateFinset, updateFinset_updateFinset_of_subset]⟩
    fun _ _ => Op.ext fun _ => funext fun _ => (e ..).trans (congrArg₂ (· + ·) (e ..) (e ..)).symm

def scalarMatrix : K →+* FiniteSiteMatrices K := (onSites ∅).comp (algebraMap _ _)

@[simp] theorem smul_scalarMatrix (g : Sym) (c : K) : g • scalarMatrix c = scalarMatrix c := (exists_onSites ∅ _).choose_spec.1.fixed (by simp)

local notation "𝒰" => hyperfilter ℕ

variable (K) in
abbrev Germs := Germ (𝒰 : Filter ℕ) (FiniteSiteMatrices K)

instance : MulSemiringAction Sym (ℕ → FiniteSiteMatrices K) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g _ _

instance : MulSemiringAction Sym (Germs K) where
  smul_one g := congrArg Germ.const (smul_one g)
  smul_mul g x y := Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun _ => smul_mul' g _ _)

end GaussianFoundations.Laurent.Example
