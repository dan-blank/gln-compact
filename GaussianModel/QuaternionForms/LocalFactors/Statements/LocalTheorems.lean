import GaussianModel.QuaternionForms.Statement.Places
import GaussianModel.QuaternionForms.LocalFactors.ExplicitFormulaFields
import GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions
import GaussianModel.QuaternionForms.Zeros.Series.Fibre
import GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Compositum
import GaussianModel.QuaternionForms.Position.Algebra.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Spin Text.Spins
open GaussianFoundations (Flow)
open GaussianFoundations.Motives (GalQ IsFrobenius)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {κ : Measure Z}

namespace Translations
variable [α.Integral] {o : α.Place} (C : o.Completion) {s : Spot} {p : Nat.Primes}

theorem Extension.IsNumbers.isTower {E : α.Extension (.prod GalQ)} (f : E.IsNumbers) {κ D μ} (A : Arithmetic E.β κ) (s : Cone.Splits κ D μ) :
    Weil.IsTower (Flow.snd GalQ) D μ := by
  obtain ⟨S, ⟨𝓔, c, g⟩, i⟩ := A.crossing
  refine ⟨⟨mapsTo_univ .., fun _ a _ b => Prod.ext (a.trans b.symm), fun g _ => ⟨(1, g), rfl, rfl⟩⟩, 𝓔, κ, S, ⟨c, g, i, fun V o => ?_⟩, s⟩
  obtain ⟨U, le⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ⟨V.isClosed_of_isOpen o, o⟩ V.one_mem
  have := QuotientGroup.discreteTopology U.isOpen'
  refine (Extension.Frobenius.ae (f := (QuotientGroup.mk' U.toSubgroup).comp (Flow.snd GalQ).1) (f _ U.isOpen') A).mono fun p k hp j l => ?_
  obtain ⟨θ, ⟨σ, fr, e⟩, k⟩ := k hp
  refine (k j l (Flow.snd GalQ ⁻¹' (QuotientGroup.mk ⁻¹' {x : GalQ ⧸ U.toSubgroup | ∃ σ, IsFrobenius p σ ∧ ↑(σ ^ j) = x}))
    (((isOpen_discrete _).preimage (QuotientGroup.continuous_mk (N := U.toSubgroup))).preimage (map_continuous _)).measurableSet fun g z q => ⟨_, fr.conj (Flow.snd GalQ g), ?_⟩).mono
      fun _ => .imp fun _ => .imp_right fun e => le (QuotientGroup.eq.1 e)
  replace q : (Flow.snd GalQ z : GalQ ⧸ U.toSubgroup) = ↑σ ^ j := e ▸ q
  simp [q]

variable {C} in
theorem Extension.IsNumbers.exists_product {E : α.Extension (.prod GalQ)} (f : E.IsNumbers) (T : Largest C) (l : Localisation E T.M) (h : o.IsOver p) :
    ∃ (w : T.M.G ≃ₜ* WeilGroup p × S3) (ι : _), (∀ σ, (w σ).2 = T.Y.rot σ) ∧ (∀ σ, WeilGroup.weilToQuaternion (w σ) = T.Y.u σ) ∧
      (∀ σ, Flow.snd GalQ (l.r σ) = PadicAbsoluteGaloisGroup.restrict ι (WeilGroup.gal (w σ).1)) ∧ (ENNReal.ofReal (Real.log p) • T.disc.crossing).map w = WeilGroup.measure p := by
  obtain ⟨κ, A⟩ := Integral.out E
  obtain ⟨D, μ, S, d, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  obtain ⟨j, id⟩ : ∃ j : l.o.D ≃ₜ* D p, ∀ σ, (j σ).1 = σ := by rw [d]; exact ⟨.refl _, fun _ => rfl⟩
  obtain ⟨ι, w, usual, gal⟩ := (f.isTower A S).exists_usual l.B.disc j (fun σ => congrArg _ (id σ)) (by simp only [id]; exact e)
  obtain ⟨w', f, u, m⟩ := usual.exists_product (fun V n => by
    filter_upwards [eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ _ fun g => ∀ σ : T.M.G, σ * g * σ⁻¹ ∈ V).1 (T.M.covers.small n)),
      (Spot.cyclic (l.local h T.obeys).periods).isOpen_inertia.mem_nhds (one_mem _)] with g k m
    exact k (o.pos_injective (by simpa using m))) l.r l.surjective (l.crossing T.disc) T.obeys T.bot
  exact ⟨w', ι, by simp [f], u, fun σ => by rw [f, ← gal, id], m⟩

end QuaternionForms.Translations
