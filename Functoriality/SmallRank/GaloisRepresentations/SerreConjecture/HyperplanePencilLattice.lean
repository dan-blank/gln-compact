import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
section
open Module
open scoped Classical
noncomputable section
namespace TotallyRealModularity.H.qc.HyperplanePencil
section pencil
variable {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]

lemma card_off [Fintype V] (v : V →ₗ[K] K) (S : Submodule K V) (h : ¬ S ≤ LinearMap.ker v) :
    Nat.card K * (Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0).card = (Nat.card K - 1) * Nat.card S := by
  let f : S →ₗ[K] K := v.comp S.subtype
  have hf : f ≠ 0 := fun e => h fun x hx => by
    have := congrArg (fun u : S →ₗ[K] K => u ⟨x, hx⟩) e
    simpa [f] using this
  have sj := LinearMap.surjective hf
  have c1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have c2 : Nat.card (S ⧸ LinearMap.ker f) = Nat.card K := Nat.card_congr (f.quotKerEquivOfSurjective sj).toEquiv
  have c3 : Nat.card (LinearMap.ker f) = (Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0).card := by
    rw [← Nat.card_eq_fintype_card (α := ↥(Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0)) |>.trans (Fintype.card_coe _)]
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1.2, LinearMap.mem_ker.1 x.2⟩⟩,
      fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).2.1⟩, LinearMap.mem_ker.2 (Finset.mem_filter.1 x.2).2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have c4 : Nat.card S = (Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0).card + (Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0).card := by
    have : (Finset.univ.filter fun x : V => x ∈ S).card = Nat.card S := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_of_subtype _ (by simp)).symm
    rw [← this, ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x : V => x ∈ S) (fun x => v x ≠ 0), Finset.filter_filter, Finset.filter_filter]
    simp only [not_not, add_comm]
  rw [c2, c3] at c1
  generalize (Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0).card = a at *
  generalize (Finset.univ.filter fun x : V => x ∈ S ∧ v x = 0).card = b at *
  generalize Nat.card S = s at *
  have q1 : 1 ≤ Nat.card K := Nat.card_pos
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le q1
  rw [hq, Nat.add_sub_cancel_left]
  rw [hq] at c1
  subst c4
  nlinarith

theorem pencil [Module.Finite K V] (v : V →ₗ[K] K) (W : K → Submodule K V) (hd : ∀ t, finrank K V ≤ finrank K (W t) + 1)
    (hn : ∀ t, ¬ W t ≤ LinearMap.ker v) (hi : ∀ t s, t ≠ s → W t ⊓ W s ≤ LinearMap.ker v) (x : V) (hx : v x ≠ 0) :
    ∃ t, x ∈ W t := by
  have : Finite V := Module.finite_of_finite K
  have := Fintype.ofFinite V
  have := Fintype.ofFinite K
  let A : Submodule K V → Finset V := fun S => Finset.univ.filter fun x : V => x ∈ S ∧ v x ≠ 0
  have hT : ¬ (⊤ : Submodule K V) ≤ LinearMap.ker v := fun h => hx (h Submodule.mem_top)
  have d : Set.PairwiseDisjoint (↑(Finset.univ : Finset K)) fun t => A (W t) := fun t _ s _ n =>
    Finset.disjoint_left.2 fun y a b => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at a b
      exact a.2 (hi t s n ⟨a.1, b.1⟩)
  have sub : (Finset.univ.biUnion fun t => A (W t)) ⊆ A ⊤ := fun y hy => by
    obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 hy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨Submodule.mem_top, h.2⟩
  have q1 : 1 < Nat.card K := Finite.one_lt_card
  have n1 : 1 ≤ finrank K V := by
    by_contra c
    have : Subsingleton V := (Module.finrank_zero_iff (R := K)).1 (by omega)
    exact hx (by rw [Subsingleton.elim x 0, map_zero])
  have cT := card_off v ⊤ hT
  have ct := fun t => card_off v (W t) (hn t)
  have cV : Nat.card (⊤ : Submodule K V) = Nat.card K ^ finrank K V := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Module.natCard_eq_pow_finrank (K := K) (V := V)]
  have cW : ∀ t, Nat.card K ^ (finrank K V - 1) ≤ Nat.card (W t) := fun t => by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := W t)]
    exact Nat.pow_le_pow_right (n := Nat.card K) (by omega) (by have := hd t; omega)
  have le : (A ⊤).card ≤ (Finset.univ.biUnion fun t => A (W t)).card := by
    rw [Finset.card_biUnion d]
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < Nat.card K)
    change Nat.card K * (Finset.univ.filter fun x : V => x ∈ (⊤ : Submodule K V) ∧ v x ≠ 0).card ≤ _
    rw [cT, cV, Finset.mul_sum]
    have : ∀ t ∈ (Finset.univ : Finset K), (Nat.card K - 1) * Nat.card K ^ (finrank K V - 1) ≤ Nat.card K * (A (W t)).card :=
      fun t _ => (ct t).symm ▸ Nat.mul_le_mul_left _ (cW t)
    refine le_trans ?_ (Finset.sum_le_sum this)
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le n1
    rw [hm, Nat.add_sub_cancel_left, add_comm, pow_succ]
    apply le_of_eq; ring
  have e := Finset.eq_of_subset_of_card_le sub le
  have : x ∈ A ⊤ := by simp [A, hx]
  rw [← e] at this
  obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 this
  exact ⟨t, (Finset.mem_filter.1 h).2.1⟩
end pencil
end TotallyRealModularity.H.qc.HyperplanePencil
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open EllipticTateModule (ez zO)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleCupProduct
open HyperplanePencil
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

lemma eps_int (g : G) : ∃ n : ℕ, (l : OE E) ∣ integralCyclotomicChar E g - n ∧ ek l g = (n : kl l) := by
  obtain ⟨d, e⟩ : (l : ℤ_[l]) ∣ (ez l g : ℤ_[l]) - ((PadicInt.toZMod (ez l g : ℤ_[l])).val : ℕ) := by
    have := PadicInt.toZMod_spec (ez l g : ℤ_[l])
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at this
    exact_mod_cast this
  refine ⟨(PadicInt.toZMod (ez l g : ℤ_[l])).val, ⟨OrdinaryLocalFamily.padicIntInclusion₂ E d, ?_⟩, rfl⟩
  have := congrArg (OrdinaryLocalFamily.padicIntInclusion₂ E) e
  simp only [map_sub, map_natCast, map_mul] at this
  exact this

def kE (E : Cf l) : Subfield (kl l) where
  carrier := Set.range (rs E)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    by_cases h : rs E a = 0
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨u, rfl⟩ := unit_iff.2 fun n => h (residue_eq_zero_iff_norm_lt_one₃.2 n)
      exact ⟨(u⁻¹ : (OE E)ˣ), eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩
def rk (E : Cf l) : OE E →+* kE E := (rs E).codRestrict (kE E) fun o => ⟨o, rfl⟩
@[simp] lemma rk_val (o : OE E) : (rk E o : kl l) = rs E o := rfl
def CyclotomicCocycleSubmodule (k : Subfield (kl l)) (D : Subgroup G) : Submodule k (G → k) where
  carrier := {w | (∀ g, g ∉ D → w g = 0) ∧ Coc D (ek l) (fun g => (w g : kl l)) ∧ IsOpenSubgroupInvariant D fun g => (w g : kl l)}
  add_mem' := by
    rintro a b ⟨a1, a2, N, fN, hN⟩ ⟨b1, b2, M, fM, hM⟩
    refine ⟨fun g hg => by simp [a1 g hg, b1 g hg], fun g hg h hh => ?_, N ⊔ M, fd_sup fN fM, fun g hg h hh => ?_⟩
    · have := a2 g hg h hh
      have := b2 g hg h hh
      simp only [Pi.add_apply, Subfield.coe_add] at *
      linear_combination a2 g hg h hh + b2 g hg h hh
    · have := hN g hg h ⟨hh.1, Gal_sup_le_left hh.2⟩
      have := hM g hg h ⟨hh.1, Gal_sup_le_right hh.2⟩
      simp only [Pi.add_apply, Subfield.coe_add] at *
      rw [hN g hg h ⟨hh.1, Gal_sup_le_left hh.2⟩, hM g hg h ⟨hh.1, Gal_sup_le_right hh.2⟩]
  zero_mem' := ⟨fun _ _ => rfl, fun g _ h _ => by simp, ⊥, inferInstance, fun g _ h _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, N, fN, hN⟩
    refine ⟨fun g hg => by simp [a1 g hg], fun g hg h hh => ?_, N, fN, fun g hg h hh => ?_⟩
    · have := a2 g hg h hh
      simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul] at *
      linear_combination (c : kl l) * this
    · have := hN g hg h hh
      simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul] at *
      rw [this]
end TotallyRealModularity.H.qc.CocycleCupProduct
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLattice
open HyperplanePencil CocycleCupProduct
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

section red
variable {D : Subgroup G} {ψ : G → (OE E)ˣ} {m : ℕ} {f : Fin m → G → OE E}
lemma residue_cyclotomic_eq_residualCyclotomic (g : G) : rs E (integralCyclotomicChar E g) = ek l g := by
  obtain ⟨n, ⟨y, hy⟩, e⟩ := eps_int (E := E) g
  have := congrArg (rs E) hy
  simp only [map_sub, map_natCast, map_mul, CharP.cast_eq_zero, zero_mul, sub_eq_zero] at this
  rw [this, e]
end red
end TotallyRealModularity.H.qc.CocycleLattice
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleHyperplaneCover
open HyperplanePencil CocycleCupProduct CocycleLattice
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {D : Subgroup G}

lemma cocycle_coe_of_mem {k : Subfield (kl l)} {w : G → kE E} (h : w ∈ CyclotomicCocycleSubmodule (kE E) D) (s : kE E ≤ k) : IsLocallyConstantCyclotomicCocycle k D fun g => (w g : kl l) :=
  ⟨h.2.1, h.2.2, fun g _ => s (w g).2⟩
structure IsCocycleValuation (D : Subgroup G) (v : (G → kl l) → kl l) : Prop where
  lin : ∀ c c' (a b : kl l), IsLocallyConstantCyclotomicCocycle ⊤ D c → IsLocallyConstantCyclotomicCocycle ⊤ D c' → v (fun g => a * c g + c' g + (ek l g - 1) * b) = a * v c + v c'
  con : ∀ c c', (∀ g ∈ D, c g = c' g) → v c = v c'
  val : ∀ k c, IsLocallyConstantCyclotomicCocycle k D c → v c ∈ k
lemma cocycle_zero₂ : IsLocallyConstantCyclotomicCocycle (⊤ : Subfield (kl l)) D fun _ => 0 := ⟨fun g _ h _ => by simp, ⟨⊥, inferInstance, fun _ _ _ _ => rfl⟩, fun _ _ => trivial⟩
lemma IsCocycleValuation.zero {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) : v (fun _ => 0) = 0 := by
  have := h.lin _ _ 1 0 cocycle_zero₂ cocycle_zero₂
  simp only [one_mul, add_zero, mul_zero] at this
  exact left_eq_add.1 this
def vL {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) : CyclotomicCocycleSubmodule (kE E) D →ₗ[kE E] kE E where
  toFun w := ⟨v fun g => (w.1 g : kl l), h.val _ _ (cocycle_coe_of_mem w.2 le_rfl)⟩
  map_add' a b := Subtype.ext (by
    have := h.lin _ _ 1 0 (cocycle_coe_of_mem a.2 le_top) (cocycle_coe_of_mem b.2 le_top)
    simp only [one_mul, mul_zero, add_zero] at this
    exact this)
  map_smul' c a := Subtype.ext (by
    have := h.lin _ _ c 0 (cocycle_coe_of_mem a.2 le_top) cocycle_zero₂
    simp only [add_zero, mul_zero] at this
    rw [h.zero, add_zero] at this
    exact this)
@[simp] lemma coe_vL_eq_apply {v : (G → kl l) → kl l} (h : IsCocycleValuation D v) (w : CyclotomicCocycleSubmodule (kE E) D) : (vL h w : kl l) = v fun g => (w.1 g : kl l) := rfl
end TotallyRealModularity.H.qc.CocycleHyperplaneCover
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL)
open LocalLiftingRing.B (Mx EntrywiseNormLe)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLiftClasses
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

lemma intCast_eq_zero_of_norm_lt_one {n : ℤ} (h : ‖(n : Ql l)‖ < 1) : (n : ZMod l) = 0 := by
  have e : residue (Ol l) (n : Ol l) = 0 := res_iff.2 (by simpa using h)
  rw [map_intCast, CharP.intCast_eq_zero_iff (kl l) l] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n l).2 e
lemma hz {p : Ql l} {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (hp : ‖p‖ = q) {e : ℤ} (h : ‖(e : Ql l) * p‖ ≤ q ^ 2) : (e : ZMod l) = 0 := by
  refine intCast_eq_zero_of_norm_lt_one (lt_of_le_of_lt ?_ q1)
  rw [norm_mul, hp, sq] at h
  exact le_of_mul_le_mul_right h q0
end TotallyRealModularity.H.qc.CocycleLiftClasses
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module Filter
open PolarisedDeformation (integralCyclotomicChar)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.Q (Coc IsOpenSubgroupInvariant CupProductIsCoboundary IsLocallyConstantCyclotomicCocycle IsAdditiveCharacterModL)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.qc.CocycleLiftCharacters
open HyperplanePencil CocycleCupProduct CocycleLattice CocycleHyperplaneCover CocycleLiftClasses
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l}

section zc
variable {D : Subgroup G} {z : (OE E)ˣ}
def zc (z : (OE E)ˣ) (a : G → ZMod l) (g : G) : (OE E)ˣ := z ^ (a g).val
end zc
variable {F : Fld} {P : Ideal Zb}
end TotallyRealModularity.H.qc.CocycleLiftCharacters
end
end
