import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j : Qb →+* Qp p} {n : ℕ} {k k' : Fld}

theorem ind_j0 (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) {g : G} (hg : g ∈ Dec P) :
    Ind ((Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb)) P :=
  Ind.smul (by rw [mem_Dec.1 hg]; exact Classical.epsilon_spec (exists_ind hP hp))

theorem hodgeWeight_eq_of_hasHodgeTateWeights (hL : T.HodgeTateDeRhamProperties p) (t : LocalLiftingRing.At p k P) {g : G} (hg : g ∈ Dec P) {χ : G → (Ol p)ˣ} {a : ℤ}
    (e : j = (Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb))
    (h : IsHodgeTateLocal (localGaloisComap j k P) (c1 (pullbackCharacter₂ j χ))) (w : HasHT (localGaloisComap j k P) (c1 (pullbackCharacter₂ j χ)) 1 {a}) :
    hw p P χ g = a := by
  have hj : Ind j P := e ▸ ind_j0 t.2.1 t.2.2 hg
  have := t.1
  have r : ∀ k', k ≤ k' → FiniteDimensional ℚ k' →
      HasHT (localGaloisComap j k' P) (localPullbackRep j (dg (n := 1) fun _ => χ)) 1 {a} := fun k' le _ => by
    rw [pullback_diagonal]
    exact (((local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (fun _ a => loc_mono le a) (X := 1) (by simp)).2.2.2.1
      h).2 _ _).1 w
  obtain ⟨k₁, f₁, h₁⟩ := Classical.epsilon_spec (p := fun a : ℤ => ∃ k : Fld, FiniteDimensional ℚ k ∧
    ∀ k' : Fld, k ≤ k' → FiniteDimensional ℚ k' →
      HasHT (localGaloisComap j k' P) (localPullbackRep j (dg (n := 1) fun _ => χ)) 1 {a}) ⟨a, k, t.1, r⟩
  subst e
  exact Multiset.singleton_inj.1
    ((h₁ (k ⊔ k₁) le_sup_right inferInstance).uniq (r _ le_sup_left inferInstance))

theorem dR_weights_comp_eq_map_hw (hL : T.HodgeTateDeRhamProperties p) {χ : Fin n → G → (Ol p)ˣ} {M} (d : deRhamWithHodgeTateWeights n p k P (dg χ) M) {g : G}
    (hg : g ∈ Dec P) : M ((Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb)) =
      Finset.univ.val.map fun i => hw p P (χ i) g := by
  obtain ⟨a, b⟩ := d.2 _ (ind_j0 d.1.2.1 d.1.2.2.1 hg)
  rw [pullback_diagonal] at a b
  obtain ⟨-, y2, y3⟩ := hL.diag n _ _ a.1.1
  have t := fun l => hL.hodgeTateOfDeRham _ _ _ (y2.1 a l)
  refine b.uniq (y3 1 _ fun l => ⟨t l, ?_⟩)
  obtain ⟨w, hw'⟩ := ht_one (t l) 1
  rwa [hodgeWeight_eq_of_hasHodgeTateWeights hL d.1.at hg rfl (t l) hw']

theorem exists_cyc (hL : T.HodgeTateDeRhamProperties p) (c : Fin n → ℕ) (t : LocalLiftingRing.At p k P) :
    ∃ χ : Fin n → G → (Ol p)ˣ, (∀ i g, eps p g ^ c i * ((χ i g : Ol p) : Ql p) = 1) ∧
      cris n p k P (dg χ) ∧ deRhamWithHodgeTateWeights n p k P (dg χ) fun _ => Finset.univ.val.map fun i => (c i : ℤ) := by
  choose χ h1 _ using fun i => LocalLiftingRing.exists_theta (l := p) (c i)
  have := t.1
  have key : ∀ j, Ind j P → ∀ i, Crys (localGaloisComap j k P) (c1 (pullbackCharacter₂ j (χ i))) ∧
      HasHT (localGaloisComap j k P) (c1 (pullbackCharacter₂ j (χ i))) 1 {(c i : ℤ)} := fun j hj i => by
    obtain ⟨a, b⟩ := hL.triv 1 _ (isOpen_localGaloisSubgroup hj k)
    have e : ∀ g ∈ localGaloisComap j k P, (c1 (pullbackCharacter₂ j (χ i)) g).val =
        ((epsL g ^ (-(c i : ℤ)) : (Qp p)ˣ) : Qp p) • ((1 : LRep p 1) g).val := fun g _ => by
      have := h1 i (res j g)
      rw [eps_res] at this
      ext x y
      obtain rfl : x = y := Subsingleton.elim x y
      simp [dgL, pullbackCharacter₂, ← eq_inv_of_mul_eq_one_right this]
    exact ⟨(hL.twist 1 _ _ _ _ e).1 a, by simpa using hasHT_of_epsL_zpow_twist hL _ e (b 1)⟩
  have c : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j (dg χ)) := fun j hj => by
    rw [pullback_diagonal]; exact (hL.diag n _ _ (isOpen_localGaloisSubgroup hj k)).1.2 fun i => (key j hj i).1
  refine ⟨χ, h1, cris_mk t c, dR_of_forall_deR_hasHT t fun j hj => ⟨hL.cris_dR _ _ _ (c j hj), ?_⟩⟩
  rw [pullback_diagonal]
  exact (hL.diag n _ _ (isOpen_localGaloisSubgroup hj k)).2.2 1 _ fun i =>
    ⟨hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (key j hj i).1), (key j hj i).2⟩

theorem IsWeilDeligneRepOf.congr {H : Subgroup (Γ p)} {ρ : LRep p n} {r r' N} (h : IsWeilDeligneRepOf H ρ r N)
    (e : ∀ g ∈ H, r' g = r g) : IsWeilDeligneRepOf H ρ r' N := by
  obtain ⟨a, H', W, b, c, d, f, g⟩ := h
  exact ⟨a, H', W, b, c, d, f, fun x hx u v w => e x hx ▸ g x hx u v w⟩

end PadicHodge
