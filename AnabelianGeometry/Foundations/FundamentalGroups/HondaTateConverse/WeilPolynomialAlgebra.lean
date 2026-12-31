import AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.ZetaPurityStatements

namespace PadicSections
namespace G

open Classical Polynomial

theorem reverse_X_sub_C_complex (a : ℂ) (ha : a ≠ 0) : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
  have h1 : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  ext n
  rw [coeff_reverse, h1]
  rcases n with _ | _ | n
  · rw [revAt_le (by norm_num)]; simp [ha]
  · rw [revAt_le (by norm_num)]; simp
  · rw [revAt_eq_self_of_lt (by omega)]; simp [coeff_X]

theorem reverse_prod_X_sub_C_complex (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) :
    ((s.map (fun a => X - C a)).prod).reverse =
      C ((s.map (fun a => -a)).prod) * (s.map (fun a => X - C a⁻¹)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_mul]; rw [← C_1, reverse_C]
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [reverse_mul_of_domain, reverse_X_sub_C_complex b (hs b (Multiset.mem_cons_self _ _)),
      ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha)), C_mul]
    ring

theorem roots_reverse_eq_map_inv (f : ℂ[X]) (hf : f.Monic) (h0 : f.coeff 0 ≠ 0) :
    f.reverse.roots = f.roots.map (·⁻¹) := by
  have hne : ∀ a ∈ f.roots, a ≠ 0 := by
    intro a ha h
    subst h
    rw [mem_roots hf.ne_zero, IsRoot, ← coeff_zero_eq_eval_zero] at ha
    exact h0 ha
  have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree
  have hc : (f.roots.map (fun a => -a)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 h
    exact hne a ha (neg_eq_zero.1 h)
  conv_lhs => rw [← e]
  rw [reverse_prod_X_sub_C_complex _ hne, roots_C_mul _ hc,
    show (f.roots.map fun a => X - C a⁻¹) = ((f.roots.map (·⁻¹)).map fun a => X - C a) by
      rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]

end G
end PadicSections
