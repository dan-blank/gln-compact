import AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.InfinitesimalCharacters
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.AutomorphicRepresentation
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Main

open NumberField IsDedekindDomain Filter AutomorphicRepresentation RamanujanSelberg

namespace ArtinSoluble.X.A12.Unr.CMFieldSatakeBound

/-- Let `f` be a cusp form over a CM field with integral infinitesimal characters. Every cusp form `h` that agrees with `f` at almost all places has Satake parameters
of absolute value 1: its exponents at an infinite place differ by integers, so the Ramanujan clause of functoriality applies. -/
theorem norm_satakeParameter_eq_one {k : Type} [Field k] [NumberField k] [IsCMField k] (f h : Form k) (near : ∀ᶠ w in cofinite, ∃ a, Sat w f.φ a ∧ Sat w h.φ a)
    (l : (k →+* ℂ) → Multiset ℤ) (hl : ∀ τ, HasInfinitesimalCharacter τ f.φ ((l τ).map fun m : ℤ => (m : ℂ))) (v : Pl k) (a : Multiset ℂ) (ha : Sat v h.φ a) :
    ∀ z ∈ a, ‖z‖ = 1 := by
  obtain ⟨⟨-, formLink, -⟩, ⟨-, -, -, infLink, -⟩, -⟩ := AutomorphicRepMainTheorems.checks
  obtain ⟨⟨⟨-, -, ⟨a', ε, r, hr⟩, -⟩, -, main⟩, -⟩ := AutomorphicRepMainTheorems.functoriality
  obtain ⟨π, hc, hu, hπ⟩ := (formLink k).2 h
  obtain ⟨hcusp, -, g, hg, hg0, hsat⟩ := (formLink k).1 h.n π hc hu
  obtain ⟨φ, hφ⟩ := ((main a' ε r hr).1 k h.n π hc).2.1
  obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
  obtain ⟨b, m, s, hb⟩ := ArtinSoluble.X.D10.AutomorphicRepresentation₂.exists_wt (hφ.2 τ)
  have hinf := infLink k h.n π τ _ b m s (hφ.2 τ) hb
  have smooth := ArtinGaloisProofs.InducedSatakeParameters.aut_smooth (π.aut g hg) (InfinitePlace.mk τ)
  have hW : π.W = ⊥ := hc.2.1
  have hg' : HasInfinitesimalCharacter τ g (Finset.univ.val.map fun i => s i + m i / 2) := by
    refine ⟨fun e => ⟨by simp, smooth.1 e, fun u x => ?_⟩, fun e he hτ => ⟨by simp, smooth.2 e he, fun u x => ?_⟩⟩
    · have h₁ := hinf.1 e u g hg
      rw [hW, Submodule.mem_bot, sub_eq_zero] at h₁
      exact congrFun h₁ x
    · have h₁ := hinf.2 e he hτ u g hg
      rw [hW, Submodule.mem_bot, sub_eq_zero] at h₁
      exact congrFun h₁ x
  have heq := GeneralLinearForms.Main.Top.s_ExactTransfers_St_inU k f ⟨h.n, h.pos, g, hcusp g hg hg0⟩ τ _ _
    (near.mono fun v ⟨b, hf, hh⟩ => ⟨b, hf, hsat v b (hπ v b hh)⟩) (hl τ) hg'
  have hint i : ∃ d : ℤ, s i + m i / 2 = d := by
    have : s i + m i / 2 ∈ (l τ).map fun d : ℤ => (d : ℂ) := heq ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (Multiset.mem_map.1 this).imp fun _ h => h.2.symm
  refine ((((main a' ε r hr).2.2.2 (maximalRealSubfield k)).2.2.2.2 k (.inr ‹_›)).1 h.n π φ hc hu hφ
    (.inr (.inr (.inr (.inr (.inr (.inr ⟨τ, b, m, s, hb, fun i j => ?_⟩))))))).2.2 v a (hπ v a ha)
  obtain ⟨d, hd⟩ := hint i
  obtain ⟨e, he⟩ := hint j
  exact ⟨d - e, by simp [hd, he]⟩

end ArtinSoluble.X.A12.Unr.CMFieldSatakeBound
