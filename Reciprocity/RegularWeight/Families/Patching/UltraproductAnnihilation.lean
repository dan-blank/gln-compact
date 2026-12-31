import Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
section

noncomputable section
namespace ChangeOfWeight
namespace AnchoredKilling

theorem upKill (U : Ultrafilter ℕ) {H : ℕ → Type} [∀ n, CommRing (H n)] {X : ℕ → Type}
    [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] (f : ∀ n, H n)
    (h : ∀ᶠ n in (U : Filter ℕ), ∀ v : X n, f n • v = 0) (y : UPr U H X) : f • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show ∀ᶠ n in (U : Filter ℕ), (f • x) n = 0
    filter_upwards [h] with n hn
    exact hn (x n)

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem klKill (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ y : 𝔇.FiniteSlopeCohomology n t u (Pk.finiteQuotientModule M W) j, f n • y = 0)
    (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) : f • x = 0 :=
  Subtype.ext (funext fun W => upKill U f (h W) (x.1 W))

theorem kl0Kill (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ y : (𝔇.D n (Pk.finiteQuotientModule M W)).H j, f n • y = 0)
    (x : Pk.PlainCohomologyLimit 𝔇 M j) : f • x = 0 :=
  Subtype.ext (funext fun W => upKill U f (h W) (x.1 W))

theorem localized_limit_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ m : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, f • m = 0)
    (y : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j)) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h m s => rw [algebraMap_smul, LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk]

theorem localized_plainLimit_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (f : ∀ n, 𝔇.H n)
    (h : ∀ m : Pk.PlainCohomologyLimit 𝔇 M j, f • m = 0)
    (y : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j)) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h m s => rw [algebraMap_smul, LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk]

theorem anchored_smul_eq_zero_of_eventually (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
    (hA : IsAnchoredToCones 𝔇 t u p 𝒦 ∨ IsAnchoredToPlainComplexes 𝔇 p 𝒦) (M : ProfiniteCoefficientModule A Δ) (f : ∀ n, 𝔇.H n)
    (h : ∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (𝔇.D n (Pk.finiteQuotientModule M W)).X j), f n • v = 0)
    (j : ℕ) (v : 𝒦.K j M) : algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0 := by
  rcases hA with hA | hA
  · obtain ⟨e⟩ := hA M j
    have hk : ∀ m : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, f • m = 0 := klKill 𝔇 t u M j f fun W => by
      filter_upwards [h W] with n hn
      exact fun y => smul_cohomology_eq_zero_of_smul_cochain_eq_zero _ _ (killCone _ _ _ hn) j y
    apply e.injective
    rw [map_smul, map_zero]
    exact localized_limit_smul_eq_zero 𝔇 t u p M j f hk (e v)
  · obtain ⟨e⟩ := hA M j
    have hk : ∀ m : Pk.PlainCohomologyLimit 𝔇 M j, f • m = 0 := kl0Kill 𝔇 M j f fun W => by
      filter_upwards [h W] with n hn
      exact fun y => smul_cohomology_eq_zero_of_smul_cochain_eq_zero _ _ hn j y
    apply e.injective
    rw [map_smul, map_zero]
    exact localized_plainLimit_smul_eq_zero 𝔇 p M j f hk (e v)

theorem anchored_hecke_sub_smul_eq_zero (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
    (hA : IsAnchoredToCones 𝔇 t u p 𝒦) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (v : 𝒦.K j M) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.ut n t - 𝔇.s n u) • v = 0 := by
  obtain ⟨e⟩ := hA M j
  have hk : ∀ m : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j, (fun n => 𝔇.ut n t - 𝔇.s n u) • m = 0 :=
    klKill 𝔇 t u M j _ fun W => Filter.Eventually.of_forall fun n y =>
      coneSelf _ (𝔇.phi n t u (Pk.finiteQuotientModule M W)) (𝔇.ut n t - 𝔇.s n u) (fun j v => rfl) j y
  apply e.injective
  rw [map_smul, map_zero]
  exact localized_limit_smul_eq_zero 𝔇 t u p M j _ hk (e v)
end
end AnchoredKilling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem anchored_killing_holds : ChangeOfWeight.T.AnchoredAnnihilation := by
  intro A _ Δ _ Tp _ U 𝔇 p _ t u 𝒦 hA
  refine ⟨fun M f h j v => AnchoredKilling.anchored_smul_eq_zero_of_eventually 𝔇 t u p 𝒦 hA M f h j v, fun x M hx j v => ?_, fun hA' M j v => ?_⟩
  · have e : 𝔇.alg p x = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n x) := rfl
    rw [e]
    refine AnchoredKilling.anchored_smul_eq_zero_of_eventually 𝔇 t u p 𝒦 hA M _ (fun W => ?_) j v
    obtain ⟨k, hk⟩ := 𝔇.nil (Pk.finiteQuotientModule M W)
    filter_upwards [𝔇.lim.eventually (Filter.eventually_ge_atTop k)] with n hn
    intro i w
    have hI : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A (Pk.finiteQuotientModule M W).X) = ⊥ :=
      eq_bot_iff.2 ((Submodule.smul_mono_left (Ideal.pow_le_pow_right hn)).trans hk.le)
    have hsm : FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) x = FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      show x • z = (0 : A) • z
      rw [zero_smul]
      revert z
      show ∀ z : M.X ⧸ W.1, x • z = 0
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H z0 => rw [← Submodule.Quotient.mk_smul, hx, Submodule.Quotient.mk_zero]
    calc 𝔇.s n x • w = (𝔇.map n (FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) x)).f i w := (𝔇.map_smul n _ x i w hI).symm
      _ = (𝔇.map n (FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule M W) 0)).f i w := by rw [hsm]
      _ = 𝔇.s n 0 • w := 𝔇.map_smul n _ 0 i w hI
      _ = 0 := by rw [map_zero, zero_smul]
  · have e : 𝔇.utT p t - 𝔇.alg p u =
        algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.ut n t - 𝔇.s n u) := by
      rw [show (fun n => 𝔇.ut n t - 𝔇.s n u) = (fun n => 𝔇.ut n t) - (fun n => 𝔇.s n u) from rfl,
        map_sub]
      rfl
    rw [e, pow_two, mul_smul, AnchoredKilling.anchored_hecke_sub_smul_eq_zero 𝔇 t u p 𝒦 hA' M j v, smul_zero]

end ChangeOfWeight
end
end
