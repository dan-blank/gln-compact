import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.BaseOverCover
import GaussianModel.LanglandsGroup.Group.Main
import GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension
import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusChoice

noncomputable section
namespace LanglandsGroupTheory.Motivic
open GaussianFoundations GaussianFoundations.Integers Filter Topology Automorphic.Tower
open GaussianFoundations.Motives hiding System Tower
open GaussianFoundations.SlidingFunctions (System Motive)
open GaussianFoundations.SlidingFunctions.Packets (pre)
open Maass.Legs (covers eventually_le_covers)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} (U : Motive S ι) {w : ℤ}

theorem lie_unitary (d : ℕ) : Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin d) ℂ) := open scoped Matrix.Norms.Operator in
  Galois.noSmallSubgroups_of_injective (A := Matrix (Fin d) (Fin d) ℂ) (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective

variable (w) in
def Matches (γ : Z →ₜ* GalQ) {H : Subgroup Z} (ρ : H →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ) (p : ℕ) (z : Z) : Prop :=
  IsFrobMod p (γ z) ∧ ∀ (n : ℕ) (σ : k.fixingSubgroup), σ.1⁻¹ * γ (z ^ n) ∈ inertia p → ∃ u : H, u = z ^ n ∧
    (ρ u).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

open SlidingFunctions SlidingFunctions.Systems in
theorem eventually_matches (T : SlidingFunctions.Tower D Z) {π} (r : T.Realises U w π) :
    ∀ᶠ p in cofinite, ∀ z, T.InClass p z → Matches U w T.galois (π.comp (Packets.colour T k)) p z := by
  generalize eq : π.comp (Packets.colour T k) = ρ
  obtain ⟨V, near, through⟩ := exists_through (Packets.isOpen_pre T k.fixingSubgroup_isOpen) ρ (lie_unitary _)
  filter_upwards [r.roots, Packets.inertia_small T near, eventually_primes_iff.2 (Links.eventually_good (S := S)),
    eventually_primes_iff.2 (eventually_inertia_le k)] with p roots small good le z cls
  refine ⟨Packets.isFrobMod_of_inClass cls, fun n σ i => ?_⟩
  have := T.normal p
  have m : z ^ n ∈ pre T k.fixingSubgroup := (mul_mem_cancel_left (inv_mem σ.2)).1 (le i)
  obtain ⟨v, ⟨g, mem, e⟩, roots⟩ := ((Packets.frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually roots).exists
  replace e : (↑(g * z ^ n * g⁻¹) : Z ⧸ T.inertia p) = ↑(T.θ (p, v) ^ n) := by
    rw [← conj_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 e, QuotientGroup.mk_pow]
  obtain ⟨m', same⟩ := ((through (QuotientGroup.mk' (T.inertia p)) fun _ h => small ((QuotientGroup.eq_one_iff _).1 h)).comp (·.1.charpoly)).alike
    (fun a s => by
      simp only [Function.comp]
      rw [map_mul ρ _ s⁻¹, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]) ⟨_, m⟩ ⟨⟨g, mem⟩, e⟩
  subst eq
  refine ⟨⟨_, m⟩, rfl, (congrArg Polynomial.roots same).symm.trans ((roots n _ ⟨_, m'⟩ rfl rfl).trans (congrArg _ ?_))⟩
  have G := (good.isGood ι).of_mem (S.isChar ι) U.char_mem
  have j := T.galois_inertia p _ (QuotientGroup.eq.1 e)
  rw [map_mul, map_inv] at j
  rw [← eigen_char, ← eigen_char]
  refine eigen_congr fun l => (G.apply_pow j l).trans (.trans ?_ (G.apply_pow i l))
  rw [map_mul, map_mul, map_inv, conj_pow, mul_assoc, U.isMotive.isChar.mem_classes.2 (T.galois g) mem, inv_mul_cancel_right]

end LanglandsGroupTheory.Motivic
