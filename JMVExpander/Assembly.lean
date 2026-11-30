/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Assembly.lean — the paper's statements from the two analytic inputs.
Everything here is unconditional given `Iface.PsiChiPrimitive` and `Iface.PsiZeta`.
-/
import JMVExpander.Glue.Thm11
import JMVExpander.PrimeLi.Main
import JMVExpander.CharSum.Main
import JMVExpander.Mixing.Main
import JMVExpander.Asymp.Main
import JMVExpander.AsympCor.Main

namespace JMV

theorem thm11_of_psi (h1 : Iface.PsiChiPrimitive) (h2 : Iface.PsiZeta) : Iface.Thm11 :=
  Glue.thm11_of (CharSum.primeCharSum_of h1) (PrimeLi.primeCountLi_of h2)

theorem thm117_of_psi (h1 : Iface.PsiChiPrimitive) (h2 : Iface.PsiZeta) : Iface.Thm117 :=
  Asymp.thm117_of (thm11_of_psi h1 h2)

theorem cor13_of_psi (h1 : Iface.PsiChiPrimitive) (h2 : Iface.PsiZeta) : Iface.Cor13 :=
  AsympCor.cor13_of (thm11_of_psi h1 h2) Mixing.mixingLemma

end JMV

#print axioms JMV.thm11_of_psi
#print axioms JMV.thm117_of_psi
#print axioms JMV.cor13_of_psi
