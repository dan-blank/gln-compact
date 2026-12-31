import ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
namespace ArtinSoluble.G.PlaceDescent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}

theorem mem_prime_symm (h : v ∈ u.prime L) : u ∈ v.prime L := Place.prime_eq_of_mem h ▸ u.mem_prime_self _
theorem mem_prime_trans (h : x ∈ v.prime L) (h' : v ∈ u.prime L) : x ∈ u.prime L := Place.prime_eq_of_mem h' ▸ h
theorem mem_prime_of_le (le : L' ≤ L) (h : v ∈ u.prime L') : v ∈ u.prime L := let ⟨g, hg, e⟩ := h; ⟨g, le hg, e⟩
theorem smul_mem_prime (hg : g ∈ L) (v : Place p) : g • v ∈ v.prime L := ⟨g, hg, rfl⟩
theorem psmul (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h : v ∈ u.prime L) : g • v ∈ (g • u).prime L := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨_, n x hx, by simp [mul_smul]⟩
theorem pchar (h : v ∈ u.prime L) : v.char = u.char := by obtain ⟨x, hx, rfl⟩ := h; simp
theorem self_conj (hg : g ∈ L) : ∀ x ∈ L, g * x * g⁻¹ ∈ L := fun _ hx => mul_mem (mul_mem hg hx) (inv_mem hg)
theorem map_conj (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) : L.toSubgroup.map (MulAut.conj g).toMonoidHom = L := by
  have le : L.toSubgroup.map (MulAut.conj g).toMonoidHom ≤ L := by rintro _ ⟨x, hx, rfl⟩; exact n x hx
  have := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_map_of_bijective (MulAut.conj g).bijective] at this
  exact le.antisymm (Subgroup.relIndex_eq_one.1 ((Nat.mul_eq_right Subgroup.FiniteIndex.index_ne_zero).1 this))

theorem deg_smul (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (n' : ∀ x ∈ L', g * x * g⁻¹ ∈ L') : deg L L' (g • v) = deg L L' v := by
  have inj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  rw [deg, deg, ← Subgroup.relIndex_map_map_of_injective _ (v.D ⊓ L) inj, Subgroup.map_inf _ _ _ inj, map_conj n, map_conj n',
    Place.Aux.eq_map (L := (g • v).D) (K := v.D) (g := g) fun _ => Place.conj_mem_D_smul]

theorem deg_prime (G : IsGaloisExt L.toSubgroup L') (h : v ∈ u.prime L) : deg L L' v = deg L L' u := by
  obtain ⟨g, hg, rfl⟩ := h; exact deg_smul (self_conj hg) (G.conj_mem g hg)
theorem deg_eq_one : deg L L' v = 1 ↔ v.Split L L' := Subgroup.relIndex_eq_one
theorem split_prime (G : IsGaloisExt L.toSubgroup L') (h : v ∈ u.prime L) (s : u.Split L L') : v.Split L L' :=
  deg_eq_one.1 ((deg_prime G h).trans (deg_eq_one.2 s))
theorem I_le_smul (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h : v.I ≤ L) : (g • v).I ≤ L := fun x hx => by
  simpa [mul_assoc] using n _ (h (Place.mem_I_smul.1 hx))
theorem I_le_prime (G : IsGaloisExt L.toSubgroup L') (h : v ∈ u.prime L) (s : u.I ≤ L') : v.I ≤ L' := by
  obtain ⟨g, hg, rfl⟩ := h; exact I_le_smul (G.conj_mem g hg) s
theorem I_le_of_split (s : v.Split L L') (h : v.I ≤ L) : v.I ≤ L' := fun _ hx => s ⟨v.I_le_D hx, h hx⟩
theorem line_prime (hL : L ≤ D.K) (h : v ∈ u.prime L) (l : Line D u) : Line D v := by
  obtain ⟨g, hg, rfl⟩ := h; exact l.smul (D.setting_le_conjugationFixedField (hL hg))
variable (C) in
theorem exists_lift {y : C.Ω} {n : ℕ} (hn : 0 < n) {a} (h : y ^ n = C.inc a) : ∃ b, C.inc b = y :=
  IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn (h ▸ isIntegral_algebraMap)

instance (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity C.O n where
  cyc := inferInstance
  prim := by
    obtain ⟨y, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C.Ω n
    obtain ⟨b, rfl⟩ := exists_lift C (NeZero.pos n) (h.pow_eq_one.trans (map_one _).symm)
    exact ⟨b, h.of_map_of_injective C.inc_injective⟩

theorem red_root {z : C.Oˣ} {k : ℕ} (h : z ^ p ^ k = 1) : C.red z = 1 :=
  sub_eq_zero.1 (IsNilpotent.eq_zero ⟨p ^ k, by rw [sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, h]; simp⟩)
theorem bdd_union (h : Bdd W) (h' : Bdd Z) : Bdd (W ∪ Z) := by rw [Bdd, Set.image_union]; exact Set.Finite.union h h'
theorem bdd_range [Finite ι] (w : ι → Place p) : Bdd (Set.range w) := (Set.finite_range w).image _

variable [Fintype ι] [DecidableEq ι]

end ArtinSoluble.G.PlaceDescent
