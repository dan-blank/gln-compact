import GaussianModel.Arakelov.Lattices.RanksAndHeights
import GaussianModel.Arakelov.GradedModules.GaugeHomology

noncomputable section
namespace Arakelov.Motive
open GaussianVarieties GaussianFoundations.Laurent Arakelov.Lattice Matrix Function
open GaussianFoundations (Site)
open scoped ENNReal

instance instNominalSite : Nominal Site := ⟨fun s => ⟨{s}, Set.subset_univ _, Set.countable_singleton _, fun _ h => h s rfl⟩⟩

@[simp] theorem lies_site {S : Set Site} {s : Site} : Lies S s ↔ s ∈ S := by
  refine ⟨fun ⟨T, l, c, h⟩ => l (by_contra fun n => ?_), fun h => ⟨{s}, by simpa, Set.countable_singleton _, fun _ h => h s rfl⟩⟩
  classical
  obtain ⟨u, -, k⟩ := Site.exists_new Unit (c.insert s)
  have := h (.swap s (u ())) fun t m => Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)
  exact k () (.inl (by simpa using this))

variable [Ground] {ι ι' κ κ' μ ν : Type} {γ : Type*} [MulAction Sym γ] {z : γ} {g : Sym}

abbrev Space (ι : Type) := Submodule Tame (ι → Tame)

variable {U U' : Space ι} {V : Space κ} {v : ι → Tame}

instance : MulAction Sym (Space ι) where
  smul g U := ⟨U.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ g⁻¹), fun a u h => by
    have := U.smul_mem (g⁻¹ • a) (x := g⁻¹ • u) h
    rwa [show (g⁻¹ • a) • g⁻¹ • u = g⁻¹ • a • u from funext fun _ => (smul_mul' ..).symm] at this⟩
  one_smul U := Submodule.ext fun u => show (1 : Sym)⁻¹ • u ∈ U ↔ _ by simp
  mul_smul g h U := Submodule.ext fun u => show (g * h)⁻¹ • u ∈ U ↔ h⁻¹ • g⁻¹ • u ∈ U by simp [mul_smul]

theorem mem_smul : v ∈ g • U ↔ g⁻¹ • v ∈ U := .rfl
@[simp] theorem smul_mem_smul : g • v ∈ g • U ↔ v ∈ U := by simp [mem_smul]

theorem smul_space (h : ∀ v, g • v ∈ U' ↔ v ∈ U) : g • U = U' := Submodule.ext fun v => by simp [mem_smul, ← h]

@[simp] theorem smul_inf : g • (U ⊓ U') = g • U ⊓ g • U' := rfl
@[simp] theorem smul_top : g • (⊤ : Space ι) = ⊤ := rfl

def slices (f : κ → ι → μ) (U : Space ι) : Space μ := ⨅ k, U.comap (.funLeft _ _ (f k))

@[simp] theorem mem_slices {f : κ → ι → μ} {w} : w ∈ slices f U ↔ ∀ k, (fun i => w (f k i)) ∈ U := Submodule.mem_iInf _

@[simp] theorem smul_slices {f : κ → ι → μ} : g • slices f U = slices f (g • U) :=
  smul_space fun v => by simp only [mem_slices]; exact forall_congr' fun k => smul_mem_smul (v := v ∘ f k)

def tens (U : Space ι) (V : Space κ) : Space (ι × κ) := slices (fun k i => (i, k)) U ⊓ slices Prod.mk V

@[simp] theorem mem_tens {w} : w ∈ tens U V ↔ (∀ k, (fun i => w (i, k)) ∈ U) ∧ ∀ i, (fun k => w (i, k)) ∈ V := by simp [tens]

@[simp] theorem smul_tens : g • tens U V = tens (g • U) (g • V) := by simp [tens]

instance [Finite ι] [Finite κ] : Nominal (Matrix ι κ Tame) := inferInstanceAs (Nominal (ι → κ → Tame))

variable [Fintype ι] [Fintype κ]

variable {σ : Type} [Fintype σ] {I J : σ → Type} [∀ u, Fintype (I u)] [∀ u, Fintype (J u)]

def rk (U : Space ι) : ℝ := rank.real U ⊥

def size (s : ℝ) (U : Space ι) : ℝ := rk U + s * GaussianFoundations.ht (space U)

end Arakelov.Motive
