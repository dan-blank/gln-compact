import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.KummerCocycles
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateCharacters
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H
open TotallyRealModularity.FontaineLaffaille.h (Tm)
open TotallyRealModularity.H.r
noncomputable section
namespace TotallyRealModularity.H.w
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
instance chr : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (residue (Ol l))]; exact LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1))
def zk (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom dvd_rfl _
variable {D : Subgroup G}
def hm {ψ : G → (Ol l)ˣ} (h : IsOpenKernelHom D ψ) : D →* (Ol l)ˣ := MonoidHom.mk' (fun g => ψ g) fun a b => h.1 _ a.2 _ b.2
lemma fin_q {D' : Subgroup D} (op : EventuallyNearOne D fun g => ∀ h : g ∈ D, ⟨g, h⟩ ∈ D') : Finite (D ⧸ D') := by
  obtain ⟨N, fN, h⟩ := nr_iff.1 op
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  have : D'.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf D) fun g m => h g ⟨g.2, m⟩ g.2
  exact Subgroup.finite_quotient_of_finiteIndex
variable {k : Type} [Field k] in
lemma eig {ρ : Rep 2 k} (h : ¬ Irr D ρ) : ∃ v : Fin 2 → k, v ≠ 0 ∧
    ∀ g ∈ D, v 0 * ((ρ g).val *ᵥ v) 1 = v 1 * ((ρ g).val *ᵥ v) 0 := by
  simp only [Irr, not_forall, not_or] at h
  obtain ⟨V, st, n0, n1⟩ := h
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n0
  refine ⟨v, v0, fun g hg => by_contra fun n => n1 (eq_top_iff.2 fun u _ => ?_)⟩
  have hw := st g hg v hv
  generalize (ρ g).val *ᵥ v = w at *
  have d := mul_inv_cancel₀ (sub_ne_zero.2 n)
  generalize (v 0 * w 1 - v 1 * w 0)⁻¹ = x at d
  convert V.add_mem (V.smul_mem ((u 0 * w 1 - u 1 * w 0) * x) hv) (V.smul_mem ((v 0 * u 1 - v 1 * u 0) * x) hw) using 1
  ext i; fin_cases i <;> simp
  · linear_combination -u 0 * d
  · linear_combination -u 1 * d
lemma fin_dec {K A : Type} [Field K] [AddCommGroup A] [Module K A] {S : Set A} (h : S.Finite) :
    ∃ (n : ℕ) (a : Fin n → A) (φ : Fin n → A →ₗ[K] K), ∀ x ∈ S, x = ∑ i, φ i x • a i := by
  let W := Submodule.span K S
  have : Module.Finite K W := Module.Finite.span_of_finite K h
  let B := Module.finBasis K W
  choose φ hφ using fun i => LinearMap.exists_extend (B.coord i)
  refine ⟨_, fun i => (B i : A), φ, fun x hx => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : W, (u : A) = x := ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  have e : ((∑ i, B.repr u i • B i : W) : A) = u := congrArg Subtype.val (B.sum_repr u)
  rw [Submodule.coe_sum] at e
  simp only [Submodule.coe_smul] at e
  have e2 : ∀ i, φ i (u : A) = B.repr u i := fun i => LinearMap.congr_fun (hφ i) u
  simp only [e2]
  exact e.symm
lemma dec {H : Subgroup G} {f : G → kl l} (hf : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + zk l (eb l g) * f h)
    (n : EventuallyNearOne H fun g => f g = 0) :
    ∃ (q : ℕ) (a : Fin q → kl l) (f₀ : Fin q → G → ZMod l), (∀ g ∈ H, f g = ∑ i, a i * zk l (f₀ i g)) ∧
      ∀ i, (∀ g ∈ H, ∀ h ∈ H, f₀ i (g * h) = f₀ i g + eb l g * f₀ i h) ∧ EventuallyNearOne H fun g => f₀ i g = 0 := by
  obtain ⟨N, fN, hN⟩ := nr_iff.1 n
  let D' : Subgroup H := (Gal N).subgroupOf H
  have := fin_q (D := H) (D' := D') (nr_iff.2 ⟨N, fN, fun g hg _ => hg.2⟩)
  have S : (f '' (H : Set G)).Finite := (Set.finite_range fun q : H ⧸ D' => f (ot q)).subset (by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨((⟨g, hg⟩ : H) : H ⧸ D'), ?_⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul D' (⟨g, hg⟩ : H)
    have u1 : f (u : H) = 0 := hN _ ⟨(u : H).2, u.2⟩
    simp only [ot, e, Subgroup.coe_mul]
    rw [hf g hg _ (u : H).2, u1, mul_zero, add_zero])
  let _ : Module (ZMod l) (kl l) := Module.compHom (kl l) (zk l)
  have sm : ∀ (c : ZMod l) (x : kl l), c • x = zk l c * x := fun _ _ => rfl
  obtain ⟨q, a, φ, h⟩ := fin_dec (K := ZMod l) S
  refine ⟨q, a, fun i g => φ i (f g), fun g hg => ?_, fun i => ⟨fun g hg h hh => ?_, n.mono fun g _ e => by simp [e]⟩⟩
  · conv_lhs => rw [h _ ⟨g, hg, rfl⟩]
    simp only [sm, mul_comm]
  · have e : zk l (eb l g) * f h = eb l g • f h := rfl
    show φ i (f (g * h)) = φ i (f g) + eb l g * φ i (f h)
    rw [hf g hg h hh, e, map_add, map_smul, smul_eq_mul]
variable {P : Ideal Zb} {ψ : G → (Ol l)ˣ}
variable {f : G → kl l}
end TotallyRealModularity.H.w
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
open PolarisedDeformation (eta)
open TotallyRealModularity.H.i
noncomputable section
namespace TotallyRealModularity.H.w
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
def ew (w : G → (Ol l)ˣ) (g : G) : (Ol l)ˣ := integralCyclotomicCharacter₂ l g * w g
end TotallyRealModularity.H.w
end
end
