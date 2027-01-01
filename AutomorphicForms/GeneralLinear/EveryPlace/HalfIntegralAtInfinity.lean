import AutomorphicForms.GeneralLinear.Background.HalfIntegralExponents
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.InfinitesimalCharacters

open NumberField IsDedekindDomain Filter AutomorphicRepresentation

namespace GeneralLinearForms.SatakeSystemBackground

/-- A cusp form that is tempered at almost all places has half-integral exponents at infinity: by the Ramanujan clause of functoriality its parameter at infinity
is tempered, so the infinitesimal character consists of the numbers `s + l / 2` with `s` imaginary and `l` an integer. -/
theorem halfIntegralAtInfinity_of_ramanujan {F : Type} [Field F] [NumberField F] (hR : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → Ramanujan F r) :
    HalfIntegralAtInfinity F := by
  obtain ⟨⟨-, formLink, -⟩, ⟨-, -, -, infLink, temperedIff, -⟩, -⟩ := AutomorphicRepMainTheorems.checks
  obtain ⟨⟨⟨-, -, ⟨a, ε, r, hr⟩, -⟩, -, main⟩, -⟩ := AutomorphicRepMainTheorems.functoriality
  intro f hf τ
  obtain ⟨π, hc, hu, hπ⟩ := (formLink F).2 f
  obtain ⟨hcusp, -, g, hg, hg0, hsat⟩ := (formLink F).1 f.n π hc hu
  obtain ⟨φ, hφ⟩ := ((main a ε r hr).1 F f.n π hc).2.1
  have hae : ∀ᶠ v in cofinite, (φ.fin v).IsTemperedParameter :=
    (temperedIff a ε r hr F f.n π φ hc hu hφ).2.2.1 (hf.mono fun v ⟨b, hb, h1⟩ => ⟨b, hπ v b hb, h1⟩)
  obtain ⟨v, hv⟩ := hae.exists
  obtain ⟨b, l, s, hb, hs⟩ := (hR a ε r hr f.n π φ hc hu hφ (.inr (.inr (.inl ⟨v, hv⟩)))).2.1.2 τ
  have hinf := infLink F f.n π τ _ b l s (hφ.2 τ) hb
  have smooth := ArtinGaloisProofs.InducedSatakeParameters.aut_smooth (π.aut g hg) (InfinitePlace.mk τ)
  have hW : π.W = ⊥ := hc.2.1
  refine ⟨⟨f.n, f.pos, g, hcusp g hg hg0⟩, Finset.univ.val.map fun i => s i + l i / 2, hf.mono fun v ⟨b, hb, _⟩ => ⟨b, hb, hsat v b (hπ v b hb)⟩,
    ⟨fun e => ⟨by simp, smooth.1 e, fun u x => ?_⟩, fun e he hτ => ⟨by simp, smooth.2 e he, fun u x => ?_⟩⟩, fun z hz => ?_⟩
  · have h := hinf.1 e u g hg
    rw [hW, Submodule.mem_bot, sub_eq_zero] at h
    exact congrFun h x
  · have h := hinf.2 e he hτ u g hg
    rw [hW, Submodule.mem_bot, sub_eq_zero] at h
    exact congrFun h x
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨l i, by simp [hs i]; ring⟩

theorem halfIntegralExponents : HalfIntegralExponents := fun F _ _ _ =>
  halfIntegralAtInfinity_of_ramanujan fun a ε r hr => ((AutomorphicRepMainTheorems.functoriality.1.2.2 a ε r hr).2.2.2 F).2.2.1

theorem halfIntegralAtInfinity_rat : HalfIntegralAtInfinity ℚ := halfIntegralExponents ℚ

end GeneralLinearForms.SatakeSystemBackground
