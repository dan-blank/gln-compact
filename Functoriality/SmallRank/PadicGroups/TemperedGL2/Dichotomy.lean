import Functoriality.SmallRank.PadicGroups.TemperedGL2.CharacterProducts
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
section
open NumberField Filter Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.TwoCharacterPrincipalSeries
open AutomorphicRepresentationsGL hiding WBC IsCusp
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct Dat dm_class_eq_card)
variable {x : Pt}
theorem ex_str {M : Multiset (Cl x × ℕ)} (cu : CuspidalMultisegment M) (hM : ∀ p ∈ M, Ex p.1 0) (hc : Multiset.card (M.bind str) ≤ 2)
    {c : Cl x} (m : c ∈ M.bind str) (d : dm c = 1) :
    ∃ t : ℝ, (t = 0 ∨ t = 1 / 2 ∨ t = -1 / 2) ∧ ∀ u, ‖(cc c u : ℂ)‖ = ‖(u : x.K)‖ ^ t := by
  obtain ⟨p, mp, mc⟩ := Multiset.mem_bind.1 m
  have l : p.2 + 1 ≤ 2 := by
    have := (Multiset.card_le_card (Multiset.le_bind M mp)).trans hc
    simpa [str] using this
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 mc
  have hj' : j ≤ p.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have dp : dm p.1 = 1 := by rw [← d, rank_class_twist (nu_cont _)]
  refine ⟨(j : ℝ) - p.2 / 2, ?_, fun u => ?_⟩
  · have : p.2 = 0 ∨ p.2 = 1 := by omega
    rcases this with e | e
    · obtain rfl : j = 0 := by omega
      simp [e]
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [e] <;> norm_num
  · have e : cc (tw (nu x ((j : ℂ) - p.2 / 2)) p.1) = nu x ((j : ℂ) - p.2 / 2) * cc p.1 := by
      rw [cc_tw (nu_cont _) (by omega), dp]
      exact congrArg (· * cc p.1) (MonoidHom.ext fun u => pow_one (nu x ((j : ℂ) - p.2 / 2) u))
    have e2 := hM p mp u
    rw [e]
    show ‖((nu x _ u * cc p.1 u : ℂˣ) : ℂ)‖ = _
    rw [Units.val_mul, norm_mul, AutomorphicTensorProduct.norm_nu, e2]; simp
theorem aux {ρ : Rp (GLv (Fin 2) x.v)} (g : ρ.Good) {M} (h : IsUnlinkedSegmentProduct (cl ρ) M) (hM : ∀ p ∈ M, Ex p.1 0) :
    SCusp ρ ∨ ∃ (χ : Fin 2 → Chr x) (t : Fin 2 → ℝ), AutomorphicComparison.IsSubquotientRep (PS (χ 0) (χ 1)) ρ ∧
      ∀ i, (t i = 0 ∨ t i = 1 / 2 ∨ t i = -1 / 2) ∧ ∀ u, ‖(χ i u : ℂ)‖ = ‖(u : x.K)‖ ^ t i := by
  have d2 : dm (cl ρ) = 2 := by rw [dm_class_eq_card g]; simp
  obtain ⟨L, hc, he⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  have hs : M.bind str = L := h.supp.symm.trans (he.sq.supp_eq_of_subquotient_supercuspidal hc)
  obtain ⟨sum, pos⟩ := he.dim
  rw [d2] at sum
  match L, hc, he, hs, sum, pos with
  | [], _, _, _, sum, _ => simp at sum
  | [c], hc, he, _, sum, pos =>
    have e : cl ρ = c := (LocalHarmonicAnalysis.LinkedSegments.self_aux (pos c (by simp))).2 _ he.sq
    exact Or.inl (e ▸ hc c (by simp) : Cu (cl ρ)).sc
  | c₁ :: c₂ :: c₃ :: l, _, _, _, sum, pos =>
    have := pos c₁ (by simp)
    have := pos c₂ (by simp)
    have := pos c₃ (by simp)
    simp at sum
    omega
  | [c₁, c₂], hc, he, hs, sum, pos =>
    have p₁ := pos c₁ (by simp)
    have p₂ := pos c₂ (by simp)
    have d₁ : dm c₁ = 1 := by simp at sum; omega
    have d₂ : dm c₂ = 1 := by simp at sum; omega
    obtain ⟨χ₁, k₁, rfl⟩ := exists_charClass_of_dim_eq_one d₁
    obtain ⟨χ₂, k₂, rfl⟩ := exists_charClass_of_dim_eq_one d₂
    have cd : Multiset.card (M.bind str) ≤ 2 := by rw [hs]; simp
    obtain ⟨t₁, a₁, b₁⟩ := ex_str h.cu hM cd (hs ▸ by simp) d₁
    obtain ⟨t₂, a₂, b₂⟩ := ex_str h.cu hM cd (hs ▸ by simp) d₂
    rw [centralChar_charClass k₁] at b₁
    rw [centralChar_charClass k₂] at b₂
    refine Or.inr ⟨![χ₁, χ₂], ![t₁, t₂], sq_ps (fun i => ?_) g he.sq, fun i => ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i
      · exact ⟨a₁, b₁⟩
      · exact ⟨a₂, b₂⟩
end GT.TwoCharacterPrincipalSeries
namespace GT
theorem dic : Dic := fun k _ π v ⟨_, h, hM⟩ => Or.imp id id (TwoCharacterPrincipalSeries.aux (x := WeilDeligneTheory.ptV k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) h hM)
end GT
end
end
