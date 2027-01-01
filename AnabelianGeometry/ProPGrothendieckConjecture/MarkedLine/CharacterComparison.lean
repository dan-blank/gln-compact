import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} {V : ValuationSubring Ω}
theorem maxProPUnramifiedKernel_le_ker_of_inertia_trivial {C} (l : Ge M →* Multiplicative ℤ_[p]) (c : Continuous l) (h : ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M Ω) ∉ C → ∀ s : Ge M, FinitelyGeneratedFields.In V s.1 → l s = 1) : MaxProPUnramifiedKernel M C p ≤ l.ker := fun s o => by
  refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  let φ := (PadicInt.toZModPow (p := p) m).toAddMonoidHom.toMultiplicative.comp l
  have : s ∈ φ.ker := Subgroup.mem_sInf.1 o _ ⟨inferInstance, ?_, ?_, fun V a b t i => by simp [φ, h V a b t i]⟩
  · simpa [φ] using this
  · exact ((FinitelyGeneratedFields.ab_lc p m).comp_continuous c).isOpen_fiber 0
  · rw [Subgroup.index_ker]
    have := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.dvd_prime_pow Fact.out] at this
    exact this.imp fun _ o => o.2
theorem isAlgebraic_eq_zero_of_valuation_lt_one (h : IsPlaceTrivialOnConstants k V) {c : Ω} (a : IsAlgebraic k c) (l : V.valuation c < 1) : c = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).resolve_right fun o => o (h.2 _ a.inv)
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ]
  {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsAlgClosure k κ]
end ProPGrothendieck.MarkedLine
