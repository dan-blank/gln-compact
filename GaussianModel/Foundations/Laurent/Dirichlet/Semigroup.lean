import GaussianModel.Foundations.Laurent.Dirichlet.HarmonicMeasure
import GaussianModel.Foundations.Laurent.Dirichlet.Fourier

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Label Ser

variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {φ : F →ₒ F'} {χ : F →ₒ F''} {ψ : Ser F' →ₒ Ser F''}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {𝒟 : Disc F G} {p q q' : Point φ} {P Q : Point χ}
  {f : G → ℝ} {r d d' : ℝ} {a b : Frame} {Θ : Side → Ser (Ser F)} {ν ν' μ : Measure G}

structure Moves (ψ : Ser F' →ₒ Ser F'') (r : ℝ) (p : Point φ) (P : Point χ) : Prop where
  scales : Scales ψ r
  const (x) : ψ (C (φ x)) = C (χ x)
  val : ψ.scalar p.val = P.val

namespace Point
variable (p : Point φ)

abbrev up : Point (C.comp φ) := ⟨C.scalar p.c, p.n, by simp, p.pos⟩

abbrev generic : Point (C.comp φ) := ⟨t F' * C.scalar p.c, p.n, by simp, p.pos⟩

abbrev root {k : ℕ} (l : 0 < k) : Point φ := ⟨p.c, k * p.n, p.c_ne, mul_pos l p.pos⟩

end Point

namespace Moves
variable (h : Moves ψ r p P)
include h

theorem fibre : (𝒟.fibre p).image ψ = 𝒟.fibre P :=
  have := h.scales.adic; (Cover.image_image ..).trans (congrArg _ (hom_ext (by simp [h.const]) (by simp [h.val])))

theorem c [𝒟.HasEquivalentFibres] (k : Moves ψ r q Q) : 𝒟.c P Q = (𝒟.c p q).image ψ := Disc.c_eq (by simpa only [h.fibre, k.fibre] using (𝒟.isIso p q).image ψ)

end Moves

variable (p q) in
structure Takes (X : Ser (Ser F')) (Z : Ser F') (d : ℝ) : Prop where
  pole : ∃ r, X ∈ Val₂ (-d) r
  value : Ser.eval (.id F') (p.val / q.val) (t F') X = Z

section
variable (l : q.n < p.n) {X : Ser (Ser F)}
include l

theorem Takes.mul {X X' Z Z'} : Takes p q X Z d → Takes p q X' Z' d' → Takes p q (X * X') (Z * Z') (d + d') := fun ⟨⟨_, h⟩, e⟩ ⟨⟨_, k⟩, f⟩ =>
  ⟨⟨_, neg_add d d' ▸ Val₂.mul h k⟩, by rw [eval_mul (by simpa) (by simp) (by in_plane) (by in_plane), e, f]⟩

theorem Takes.val {X Z} (h : Takes p q X Z d) (v : X ∈ Val r) : Z ∈ Val ((p.n - q.n) * -d + r) := h.pole.elim fun _ k => by
  simpa [h.value] using Val₂.eval (φ := .id F') (s := p.val / q.val) (u := t F') (mem_val₂.2 ⟨v, (mem_val₂.1 k).2⟩) (by simpa) (by simp)

end

namespace Disc.Harmonic
variable (h : 𝒟.Harmonic p q ν)
include h

theorem near (o : 𝒟.IsOuter f a b Θ) (s : Side) :
    ∀ᶠ B in balls 1, s.mul (𝒟.c p q a b B) (ev p q (Θ s)) ∈ Val (s.sign * (q.n * ∫ x, f x ∂ν) - 1 - 600 * 𝒟.D * p.n) :=
  ((h.above o s).near (((h.continuous o.continuous).const_mul _).const_mul _) (by simp)).filter_mono inf_le_left

variable [𝒟.HasEquivalentFibres]

theorem unique (k : 𝒟.Harmonic p q ν') : ν = ν' := by
  have := h.1.1; have := k.1.1
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  suffices ∀ {ν ν'}, 𝒟.Harmonic p q ν → 𝒟.Harmonic p q ν' → q.n * ∫ x, f x ∂ν ≤ q.n * ∫ x, f x ∂ν' by simpa using (this h k).antisymm (this k h)
  refine fun {ν ν'} h k => le_of_multiples (2 + 1200 * 𝒟.D * p.n) fun n => ?_
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨Θ, o, -⟩ := 𝒟.exists_outer (f := (n * f ·)) (z := b) (by fun_prop) a.fst_apart_snd (by apart)
  obtain ⟨B, ⟨-, u⟩, v, w⟩ := ((in_balls isOpen_univ trivial).and ((h.near o .left).and (k.near o .right))).exists
  simp only [o.mem_iff h.lt u, integral_const_mul, Side.sign] at v w
  linarith [o.height_le h.lt u]

end Disc.Harmonic
end GaussianFoundations.Laurent.Dirichlet
