import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.ChangeOfTypes
import Functoriality.SmallRank.Statements.TensorProductLifting.Defs
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G} {W : World m}

lemma Cyc.le (h : Cyc m F F' E₀ σ) : F ⊔ E₀ ≤ F' ⊔ E₀ := sup_le_sup_right h.sol.1 _
lemma Cyc.conjugation₂ (h : Cyc m F F' E₀ σ) (hE : ImaginaryQuadratic E₀) {a g : G} (ha : a ∈ Gal (F ⊔ E₀))
    (hg : g ∈ Gal (F' ⊔ E₀)) : a⁻¹ * g * a ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨ξ, h1, h2, -⟩ := h.hom
  have a1 := Gal_sup_le_left ha
  have g1 : g ∈ Gal F := Gal_anti h.sol.1 (Gal_sup_le_left hg)
  refine mem_Gal_sup.2 ⟨(h2 _ (mul_mem (mul_mem (inv_mem a1) g1) a1)).1 ?_,
    hE.conj a (Gal_sup_le_right hg)⟩
  rw [h1 _ (mul_mem (inv_mem a1) g1) _ a1, h1 _ (inv_mem a1) _ g1, h1.inv a1,
    (h2 g g1).2 (Gal_sup_le_left hg)]; simp
lemma Cyc.mem_iff (h : Cyc m F F' E₀ σ) {g : G} (hg : g ∈ Gal (F' ⊔ E₀)) {i j : Fin m}
    (e : (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀)) : i = j := by
  obtain ⟨ξ, h1, h2, h3⟩ := h.hom
  have a1 := fun i => Gal_sup_le_left (h.mem i)
  have g1 : g ∈ Gal F := Gal_anti h.sol.1 (Gal_sup_le_left hg)
  have := (h2 _ (mul_mem (mul_mem (inv_mem (a1 i)) g1) (a1 j))).2 (Gal_sup_le_left e)
  rw [h1 _ (mul_mem (inv_mem (a1 i)) g1) _ (a1 j), h1 _ (inv_mem (a1 i)) _ g1, h1.inv (a1 i),
    (h2 g g1).2 (Gal_sup_le_left hg), mul_one, inv_mul_eq_one, h3, h3] at this
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (Multiplicative.ofAdd.injective this)
  rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  exact Fin.ext this
lemma Cyc.rep (h : Cyc m F F' E₀ σ) (hm : 0 < m) {g : G} (hg : g ∈ Gal (F ⊔ E₀)) :
    ∃ j, (σ j)⁻¹ * g ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨ξ, h1, h2, h3⟩ := h.hom
  have : NeZero m := ⟨hm.ne'⟩
  let j : Fin m := ⟨(ξ g).toAdd.val, ZMod.val_lt _⟩
  have a1 := Gal_sup_le_left (h.mem j)
  have g1 := Gal_sup_le_left hg
  refine ⟨j, mem_Gal_sup.2 ⟨(h2 _ (mul_mem (inv_mem a1) g1)).1 ?_,
    mul_mem (inv_mem (Gal_sup_le_right (h.mem j))) (Gal_sup_le_right hg)⟩⟩
  rw [h1 _ (inv_mem a1) _ g1, h1.inv a1, h3]; simp [j]

noncomputable def cj {A : Type} (σ : Fin m → G) (θ : G → A) : Fin m → G → A := fun j g => θ ((σ j)⁻¹ * g * σ j)

lemma IsInd.diag {A : Type} [CommRing A] {θ : G → Aˣ} {w : Rep m A} (h : Cyc m F F' E₀ σ)
    (hE : ImaginaryQuadratic E₀) (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) {g : G} (hg : g ∈ Gal (F' ⊔ E₀)) :
    w g = dg (cj σ θ) g := by
  ext i j
  rw [hw g (Gal_anti h.le hg), diagonalCharacters_val₂, Matrix.diagonal_apply]
  by_cases e : i = j
  · subst e; simp [h.conjugation₂ hE (h.mem i) hg, cj]
  · rw [if_neg e, if_neg fun c => e (h.mem_iff hg c)]

noncomputable def rc (θ : G → (Ol l)ˣ) : G → (kl l)ˣ :=
  fun g => Units.map (IsLocalRing.residue (Ol l)).toMonoidHom (θ g)
lemma IsInd.red {L M : Fld} {θ : G → (Ol l)ˣ} {w : Rep m (Ol l)} (hw : IsInd L M σ θ w) :
    IsInd L M σ (rc θ) (red w) := fun g hg i j => by
  show IsLocalRing.residue _ ((w g).val i j) = _
  rw [hw g hg]; split_ifs <;> simp [rc]
lemma IsInd.ext {A : Type} [CommRing A] {L M : Fld} {θ θ' : G → Aˣ} {w w' : Rep m A}
    (hw : IsInd L M σ θ w) (hw' : IsInd L M σ θ' w') (e : ∀ g ∈ Gal M, θ g = θ' g) :
    ∀ g ∈ Gal L, w g = w' g := fun g hg => by
  ext i j
  rw [hw g hg, hw' g hg]; split_ifs with c
  exacts [by rw [e _ c], rfl]
lemma IsHom.rc {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) : IsHom H (rc θ) :=
  fun a ha b hb => by simp only [TensorProductLifting.rc, h a ha b hb, map_mul]

lemma cont_of_ker {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) {N : Fld}
    (hN : FiniteDimensional ℚ N) (h1 : ∀ g ∈ H, g ∈ Gal N → θ g = 1) :
    ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H := fun x hx => by
  refine (continuousWithinAt_const (b := ((θ x : Ol l) : Ql l))).congr_of_eventuallyEq ?_ rfl
  have : {g | x⁻¹ * g ∈ Gal N} ∈ nhds x :=
    ((isOpen_Gal N).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with g a b
  have c := mul_mem (inv_mem hx) b
  have := h x hx _ c
  rw [mul_inv_cancel_left, h1 _ c a, mul_one] at this
  rw [this]

lemma big_normal {α : Type} (T : Finset α) (k : α → Fld) (hk : ∀ a ∈ T, FiniteDimensional ℚ (k a))
    {N : Fld} (hN : FiniteDimensional ℚ N) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ IsGaloisOverRat₂ N' ∧ N ≤ N' ∧ ∀ a ∈ T, k a ≤ N' := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨N', a, b, c, -⟩ := exists_normal' hN; exact ⟨N', a, c, b, by simp⟩
  | insert x T _ ih =>
    obtain ⟨N₁, a, -, c, d⟩ := ih fun a h => hk a (by simp [h])
    obtain ⟨N', e, f, g, -⟩ := exists_normal' (fd_sup a (hk x (by simp)))
    refine ⟨N', e, g, c.trans (le_sup_left.trans f), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [le_sup_right.trans f, (d y hy).trans (le_sup_left.trans f)]
end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G} {W : World m} {X : Ext W}

def lam (m : ℕ) : Fin m → ℤ := fun j => m * (((m - 1) / 2 : ℕ) - j.val)

end TensorProductLifting
end
section

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TensorProductLifting

theorem cycEx (hC : Chebotarev) (hPT : PoitouTate) : CycEx := by
  classical
  intro r k E₀ N₀ B₀ hr _ hk hE hN₀ _
  have := hk.1
  have := nf k
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have := fd_adjoin ζ
  obtain ⟨N, fN, hNl, nN⟩ := @exists_normal (k ⊔ E₀ ⊔ N₀ ⊔ IntermediateField.adjoin ℚ {ζ})
    (fd_sup (fd_sup (fd_sup hk.1 hE.fd) hN₀) this)
  simp only [sup_le_iff] at hNl
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hNl
  have hN : GalOver k N := IsGaloisOverRat₂.over nN l1
  obtain ⟨n, hn⟩ := ram_bound fN
  set B := insert r (B₀.filter Nat.Prime) with hBd
  have hB : ∀ p ∈ B, p.Prime := by simp [hBd, hr]
  have hrB : r ∈ B := by simp [hBd]
  obtain ⟨Q₀, q1, q2, q3, -⟩ := exists_t hC l1 (B ∪ upTo n)
    (fun p a => (Finset.mem_union.1 a).elim (hB p) fun b => (mem_upTo.1 b).2) 0
  obtain ⟨p₀, pp, pQ⟩ := exists_prime_under Q₀
  have pB : p₀ ∉ B := fun a => q2 _ (Finset.mem_union_left _ a) pQ
  have pU : UnramIn p₀ N := hn p₀ pp (by_contra fun a =>
    q2 _ (Finset.mem_union_right _ (mem_upTo.2 ⟨by omega, pp⟩)) pQ)
  have hBR : ∀ p ∈ insert p₀ B, p.Prime := fun p hp => (Finset.mem_insert.1 hp).elim (· ▸ pp) (hB p)
  obtain ⟨S, hS⟩ := exists_places k (insert p₀ B) hBR
  obtain ⟨U, hU⟩ := vFinite k r hr.pos S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hr.pos
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC hN.1 (insert p₀ B) hBR (y u)
  have hplc : ∀ (P : Ideal Zb) [P.IsMaximal] (p : ℕ), (p : 𝓞 k) ∈ (placeUnderMaximalIdeal₃ k P).asIdeal ↔ (p : Zb) ∈ P :=
    fun P _ p => nat_mem_under k P p
  let T := U.image fun u => placeUnderMaximalIdeal₃ k (Q u)
  have hST : Disjoint S T := Finset.disjoint_left.2 fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hS _).1 hv
    exact hQB u p hp ((hplc _ _).1 h)
  obtain ⟨ξ, ho, hre, hun, hfr⟩ := criterion_of_PT hPT k r hr S T hST
    (fun v hv => (hS v).2 ⟨r, Finset.mem_insert_of_mem hrB, hv⟩)
    (fun v => if (p₀ : 𝓞 k) ∈ v.asIdeal then 1 else 0) (by
      intro u hu hT
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ N := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (hQB u₀ r (Finset.mem_insert_of_mem hrB)) u₀
          (z / CharactersWithLocalConditions.loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact fix_mu hr hζ (mem_Gal_adjoin.1 (Gal_anti l4 (hQs u₀ hφ)))
            (congrArg (fun x : Zb => (x : Qb)) he)
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hv
      · obtain ⟨P, hP, rfl⟩ := CharactersWithLocalConditions.exists_over v
        rw [hplc] at hv
        rw [one_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_ord hN (fun g hg => pU P hP hv hg.1) _ (y := y u₀ * ((b : k) : Qb))
          (mul_mem hyN (hN.1 (b : k).2)) (by rw [mul_pow, hy]; simp)
      · simp)
  obtain ⟨k', hs, hk', hm⟩ := cut_field hk.2 ξ ho hre
  have := hs.2.1
  have hI : ∀ (P : Ideal Zb) [P.IsMaximal], placeUnderMaximalIdeal₃ k P ∉ T → Ine P ⊓ Gal k ≤ Gal k' :=
    fun P hP h g hg => (hm ⟨g, hg.2⟩).2 (hun _ h P hP rfl ⟨g, hg.2⟩ hg.1)
  have hSm : ∀ (P : Ideal Zb) [P.IsMaximal], ∀ p ∈ insert p₀ B, (p : Zb) ∈ P → placeUnderMaximalIdeal₃ k P ∈ S :=
    fun P _ p hp h => (hS _).2 ⟨p, hp, (hplc _ _).2 h⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_frob k Q₀
  have φN : φ₀ ∈ Gal N := q3 ⟨frob_Dec hφ₀, hφ₀.1⟩
  have h0 := hfr _ (hSm Q₀ p₀ (by simp) pQ) Q₀ q1 rfl ⟨φ₀, hφ₀.1⟩ hφ₀
  rw [if_pos ((hplc _ _).2 pQ)] at h0
  refine ⟨k', fun j => φ₀ ^ j.val, ⟨hs, ⟨this, hk'⟩,
    fun j => pow_mem (Gal_anti (sup_le l1 l2) φN) _,
    fun g => if h : g ∈ Gal k then ξ ⟨g, h⟩ else 1, fun a ha b hb => ?_, fun g hg => ?_,
    fun j => ?_⟩, fun j => pow_mem (Gal_anti l3 φN) _, fun P hP hb g hg => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  · simp only [dif_pos hg]; exact (hm ⟨g, hg⟩).symm
  · simp only [dif_pos (pow_mem hφ₀.1 j.val)]
    have : (⟨φ₀ ^ j.val, pow_mem hφ₀.1 j.val⟩ : Gal k) = ⟨φ₀, hφ₀.1⟩ ^ j.val := rfl
    rw [this, map_pow, h0, ← ofAdd_nsmul, nsmul_one]
  · simp only [Off, not_forall, not_not] at hb
    obtain ⟨p, a, b, h⟩ := hb
    have hp : p ∈ B := by simp [hBd, a, b]
    have h1 := hSm P p (Finset.mem_insert_of_mem hp) h
    obtain ⟨φ, hφ⟩ := exists_frob k P
    obtain ⟨j, i, hi, m, hm', rfl⟩ := CharactersWithLocalConditions.cyc k' hs.1 hφ hg.2 hg.1
    have h2 := hfr _ h1 P hP rfl ⟨φ, hφ.1⟩ hφ
    rw [if_neg (fun h' => pB (prime_unique hP.ne_top b pp h ((hplc _ _).1 h') ▸ hp))] at h2
    exact mul_mem (mul_mem (pow_mem ((hm ⟨φ, hφ.1⟩).2 h2) j)
      (hI P (Finset.disjoint_left.1 hST h1) hi)) hm'

end TensorProductLifting
end
