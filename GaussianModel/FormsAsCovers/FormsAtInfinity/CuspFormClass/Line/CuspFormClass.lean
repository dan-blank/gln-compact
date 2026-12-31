import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.BaseDivisors
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.FinitePlaces

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex units majorant)
open Grand.Cusp (IsCusp IsForm Decays)
open FormsAsCovers.Graph (IsDivisor IsGauss IsChains Pair graph)
open FormsAsCovers.Infinity.Norm (Setup)
open Near.Copy (whole isWhole IsQuarter)
open Tests.Global (Charts)
open Tests.Cusp (weight IsTame)
open RamanujanBound.Cusp (GA)
open Polar (large)
open Capelli (IsOrbit HasCharacter Takes envelope)
open scoped ContDiff Classical

noncomputable section

section

variable {k N : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin k) ℂ ≃ₜ* GL (Fin k) (mixedEmbedding.mixedSpace E))

structure IsSmoothCusp (N : ℕ) (μ : Bool → Fin k → ℂ) (φ : GA k E → ℂ) : Prop where
  cusp : IsCusp φ
  level : ∃ M, M ∣ N ∧ ∀ h ∈ RamanujanBound.Cusp.Spectrum.principal k M E, ∀ g, φ (g * h) = φ g
  decays : Decays φ
  character (x) : ∃ f, IsOrbit ι φ x f ∧ HasCharacter μ f
  derivatives : ∀ D ∈ envelope k, ∃ ψ, Takes ι D φ ψ ∧ Decays ψ

variable {ι} {μ : Bool → Fin k → ℂ} {φ : GA k E → ℂ}

theorem IsSmoothCusp.mono {M} (h : IsSmoothCusp ι N μ φ) (l : N ∣ M) : IsSmoothCusp ι M μ φ := { h with level := h.level.imp fun _ => .imp_left (·.trans l) }

theorem IsSmoothCusp.smul (h : IsSmoothCusp ι N μ φ) (c : ℂ) : IsSmoothCusp ι N μ (c • φ) := by
  have decays {ψ : GA k E → ℂ} (d : Decays ψ) : Decays (c • ψ) := fun j => (d j).elim fun C l => ⟨‖c‖ * C, fun g => by grw [Pi.smul_apply, norm_smul, mul_left_comm, l]⟩
  have orbit {ψ x f} (o : IsOrbit ι ψ x f) : IsOrbit ι (c • ψ) x (c • f) := fun g => congrArg (c • ·) (o g)
  refine ⟨⟨h.cusp.1.const_smul c, h.cusp.2.elim fun C l => ⟨‖c‖ * C, fun g => by grw [Pi.smul_apply, norm_smul, l]⟩, by simp [h.cusp.3],
    fun j a b g => by simp [MeasureTheory.integral_const_mul, h.cusp.4 j a b g]⟩, h.level.imp fun _ l => ⟨l.1, fun x m g => congrArg (c • ·) (l.2 x m g)⟩, decays h.decays,
    fun x => (h.character x).elim fun f l => ⟨_, orbit l.1, fun e t => ?_⟩, fun D m => (h.derivatives D m).elim fun ψ l =>
      ⟨_, fun x => (l.1 x).elim fun f o => ⟨_, orbit o.1, D.map_smul c f ▸ orbit o.2⟩, decays l.2⟩⟩
  rw [smul_comm _ c, l.2 e t, smul_comm]

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {X : Type} [Divisors X] {pr : X → Pair n} {υ : X → ℝ}

theorem isHomogeneous_thom {P : Type} {Y : Tests.Space P} {k z ξ η Θ} (h : Near.IsThom Y k z ξ η Θ) : Θ.IsHomogeneous (k - 1) := by
  obtain ⟨γ, -, deg, rfl⟩ := h
  refine .add (.sum _ _ _ fun i m => ?_) deg.rename_isHomogeneous
  convert ((MvPolynomial.isHomogeneous_X ℝ ξ).pow i).mul ((MvPolynomial.isHomogeneous_X ℝ η).neg.pow (k - 1 - i)) using 1
  have := Finset.mem_range.1 m; omega

theorem exists_above {s : Set (X → ℝ)} (fin : s.Finite) (div : ∀ u ∈ s, IsDivisor u) : ∃ Z : X → ℝ, IsConvex Z ∧ 0 ≤ Z ∧ ∀ u ∈ s, (whole X).Dominates Z u := by
  have each u (m : u ∈ s) : ∀ᶠ Z in large X, (whole X).Dominates Z u := let ⟨H, d⟩ := Tests.Space.exists_dominates (isWhole.div.2 (div u m)); ⟨H, d.convex, fun _ => d.mono⟩
  obtain ⟨Z, c, k⟩ := fin.eventually_all.2 each
  obtain ⟨M, l⟩ := Divisors.exists_le c
  have m := Divisors.smul_mem (abs_nonneg M) (Divisors.majorant_mem (P := X))
  refine ⟨_, Divisors.add_mem c m, fun p => ?_, k _ (IsConvex.congr m (by simp))⟩
  have := mul_le_mul_of_nonneg_right (le_abs_self M) (Grand.Limit.majorant_pos p).le
  dsimp; linarith [neg_le_of_abs_le (l p)]

theorem eventually_setup {c : X → Grand.Chain n} (U : IsChains c) (C : ℕ) : ∀ᶠ H in large X, ∃ F : Setup (whole X), F.z = (fun p => (c p).z) ∧ F.H = H ∧ F.C = C := by
  have cz := Near.Copy.convex_z ⟨U.2, U.3⟩
  obtain ⟨u, m, e⟩ := (Patch.HasUnits.mk U.2 U.3).exists_z
  refine ⟨_, cz, fun H h => ⟨⟨⟨_, H, fun p => (c p).z_nonneg, ⟨(cz.dominates.mono h).1, h⟩, ⟨u, IsConvex.of_unit m, IsConvex.of_unit (neg_mem m), funext (by simp [e])⟩,
    fun h => IsConvex.of_limit fun ε p => ?_⟩, C, 1, le_rfl⟩, rfl, rfl, rfl⟩⟩
  obtain ⟨S, s⟩ := cz.exists_size
  have := s.nonneg
  obtain ⟨v, c, l⟩ := h (ε / (S + 1)) (by positivity)
  exact ⟨v, c, fun q => (l q).trans (by grw [(s.mono (le_add_of_nonneg_right zero_le_one)).le q]; exact le_of_eq (by field_simp))⟩

structure AreBandCutoffProfiles (η : ℝ) (ψ ρ : ℝ → ℝ) : Prop where
  band : ContDiff ℝ ∞ ψ
  le : ψ ≤ 1
  narrow (t) : ψ t ≠ 0 → |t| ≤ η
  cutoff : ContDiff ℝ ∞ ρ
  one (t) : |t| ≤ η → ρ t = 1
  wide (t) : ρ t ≠ 0 → |t| ≤ 2 * η

variable (pr υ) in
structure IsClass (C : ℕ) (L B : ℝ) (τ W D Z : X → ℝ) (ζ : ℕ → Tests.Poly X) : Prop where
  basic : IsBasic (fun p => (pr p).det) υ Z
  nonneg : 0 ≤ Z
  depth : IsDivisor τ
  near : ∃ (F : Setup (whole X)) (π : _) (u : Unit → _), F.z = (fun p => (pr p).chain.z) ∧ F.C = C ∧ IsNear F τ W D u π L B ζ ∧
    ∀ v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u, (whole X).Dominates Z v

variable (pr N) in
abbrev FiniteCharts := Charts {p | (pr p).chain.z = 0} (fun p => (pr p).chain) (fun p => graph (pr p).det) N

variable (pr) in
structure IsFamily : Prop where
  chains : IsChains fun p => (pr p).chain
  dets : IsChains fun p => (pr p).det
  good : ∃ y > 0, ∀ p, pr p ∈ Pole.good n y

variable [IsGauss (Fld n)] [NeZero n] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)

theorem IsFamily.tropical (h : IsFamily pr) (p) : FormsAsCovers.Tube.Tropical (pr p).chain (graph (pr p).det) := let ⟨_, _, k⟩ := h.good; (k p).1.1.1

theorem IsFamily.nonempty_charts [NeZero N] (h : IsFamily pr) (rank : 2 ≤ frank n) : Nonempty (FiniteCharts N pr) :=
  (Tests.Global.exists_charts ⟨h.chains.2, h.chains.3⟩ rank (fun p _ => (pr p).fixed) (fun _ => id) (fun p _ => h.tropical p) one_pos).nonempty

variable {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)

include e in
theorem IsSmoothCusp.tame {μ φ} (h : IsSmoothCusp ι N μ φ) : IsTame N φ := by
  obtain ⟨_, l, k⟩ := h.level
  obtain ⟨F, rfl⟩ := h.cusp.exists_bounded
  exact (IsTame.of_orbits e h.cusp (fun x m => DFunLike.ext _ _ (k x m)) h.decays fun x => (h.character x).imp fun _ => And.left).mono l

end

end FormsAsCovers.Infinity.True
