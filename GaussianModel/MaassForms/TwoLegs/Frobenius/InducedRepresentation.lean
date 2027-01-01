import GaussianModel.MaassForms.TwoLegs.Frobenius.IdeleClassCharacters
import GaussianModel.Foundations.Zeros.HarmonicAnalysis.CompleteReducibility

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open GaussianFoundations.Ideles (U pos)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ℓ : ℕ}
  (A : Artin F N ℓ) {χ : Cl F →ₜ* Circle} {z w g : Z} {c c' : Cl F}

theorem div_mem_units (h : (z, c) ∈ A.rel) (k : (z, c') ∈ A.rel) : c / c' ∈ units F ℓ := A.ker.1 (by simpa using div_mem h k)

theorem rel_conj (m : g ∈ A.group) (h : (z, c) ∈ A.rel) : (g * z * g⁻¹, c) ∈ A.rel := by
  obtain ⟨d, k⟩ := A.mem_group.1 m
  simpa using mul_mem (mul_mem k h) (inv_mem k)

theorem mul_mem_group : z * w ∈ A.group ↔ (z ∈ A.group ↔ w ∈ A.group) := Subgroup.mul_mem_iff_of_index_two A.index

theorem conj_mem_group : g * z * g⁻¹ ∈ A.group ↔ z ∈ A.group := by simp only [mul_mem_group, inv_mem_iff]; tauto

theorem real_mem_group (t) : Z.real t ∈ A.group := by rw [← add_halves t, Z.real_add, mul_mem_group]

theorem isClosed_rel {C : Set (Cl F)} (h : IsClosed C) : IsClosed {z | ∃ c ∈ C, (z, c) ∈ A.rel} := IsSeqClosed.isClosed fun x z m t => by
  choose c mc m using m
  obtain ⟨d, -, φ, mono, lim⟩ := (Ideles.Facts.isCompact_preimage_pos (K := F) (t.isCompact_insert_range.image Z.continuous_pos)).tendsto_subseq
    (x := c) fun n => ⟨x n, by simp, A.pos_eq (m n)⟩
  exact ⟨d, h.mem_of_tendsto lim (.of_forall fun _ => mc _), A.closed.mem_of_tendsto ((t.comp mono.tendsto_atTop).prodMk_nhds lim) (.of_forall fun _ => m _)⟩

theorem isClopen_group : IsClopen (A.group : Set Z) :=
  have c : IsClosed (A.group : Set Z) := by convert isClosed_rel A isClosed_univ; ext; simp [A.mem_group]
  have : A.group.FiniteIndex := ⟨by simp [A.index]⟩
  ⟨c, Subgroup.isOpen_of_isClosed_of_finiteIndex _ c⟩

theorem eventually_rel {G : Type} [Group G] [TopologicalSpace G] (f : Cl F →ₜ* G) (k : ∀ u ∈ units F ℓ, f u = 1) (h : (z, c) ∈ A.rel) {V}
    (n : V ∈ 𝓝 (f c)) : ∀ᶠ w in 𝓝 z, ∃ c, (w, c) ∈ A.rel ∧ f c ∈ V := by
  obtain ⟨O, sub, o, m⟩ := mem_nhds_iff.1 n
  filter_upwards [(isClopen_group A).2.mem_nhds (A.mem_group.2 ⟨c, h⟩), (isClosed_rel A (o.preimage (map_continuous f)).isClosed_compl).compl_mem_nhds (x := z)
    fun ⟨d, no, r⟩ => no (by have := k _ (div_mem_units A r h); rw [map_div, div_eq_one] at this; simpa [this])] with w m no
  exact (A.mem_group.1 m).imp fun d r => ⟨r, sub (by_contra fun n => no ⟨d, n, r⟩)⟩

theorem exists_small {M} (n : M ≠ 0) : ∃ V ∈ 𝓝 (1 : Z), ∀ I : Subgroup Z, (I : Set Z) ⊆ V → ∀ z ∈ I, ∃ c ∈ U F M, (z, c) ∈ A.rel := by
  have closed : IsClosed ((U F M ⊔ units F ℓ : Subgroup (Cl F)) : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (Ideles.isCompact_U.mul isCompact_units).isClosed
  have zero c (m : c ∈ U F M ⊔ units F ℓ) : pos c = 0 := Ideles.pos_of_U (sup_le (Ideles.U_le (one_dvd M)) units_le m)
  let f := (Ideles.toQuotient _ closed zero).map
  obtain ⟨V, nhds, small⟩ := Ideles.lie_quotient (closed := closed) (zero := zero) n le_sup_left
  have k u (m : u ∈ units F ℓ) : f u = 1 := Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_right m)
  refine ⟨_, eventually_rel A f k (z := 1) (c := 1) (V := V) (one_mem _) (by rwa [map_one]), fun I sub z m => ?_⟩
  obtain ⟨c, r, -⟩ := sub m
  have : f c = 1 := Subgroup.zpowers_eq_bot.1 (small _ (Subgroup.forall_mem_zpowers.2 fun j => by
    obtain ⟨d, s, v⟩ := sub (zpow_mem m j)
    have := k _ (div_mem_units A (c' := c ^ j) s (zpow_mem r j))
    rw [map_div, div_eq_one, map_zpow] at this
    rwa [← this]))
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 (Ideles.toQuotient_eq_one.1 this)
  exact ⟨a, ha, by simpa using div_mem r (A.ker.2 hb)⟩

def Adapted (χ : Cl F →ₜ* Circle) : Prop := ∀ t c, (Z.real t, c) ∈ A.rel → χ c = 1

open Classical in
def value (P : Cl F → ℂ) (z : Z) : ℂ := if h : ∃ c, (z, c) ∈ A.rel then P h.choose else 0

theorem exists_flip : ∃ g, g ∉ A.group := by
  by_contra! h
  simpa [(Subgroup.eq_top_iff' _).2 h] using A.index

def flip : Z := (exists_flip A).choose

@[simp] theorem flip_notMem : flip A ∉ A.group := (exists_flip A).choose_spec

def ind (P : Cl F → ℂ) (z : Z) : ℂ := value A P z + value A P (flip A * z * (flip A)⁻¹)

end Maass.Legs.Frobenius
