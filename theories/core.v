(******************************************************************************)
(* This file serves as a foundation for future formalizations in              *)
(* Combinatorics on Words.                                                    *)
(* Definitions marked with an asterisk * come from MathComp's seq.v.          *)
(*                                                                            *)
(*           * take n s == the prefix of s of size n.                         *)
(*       * prefix s1 s2 <=> s1 is a prefix of s2.                             *)
(*        sprefix s1 s2 <=> s1 is a strict prefix of s2.                      *)
(*                      := (prefix s1 s2) && |s1|` < |s2|`.                   *)
(*      prefcompa s1 s2 <=> s1 and s2 are prefix comparable.                  *)
(*                      := (prefix s1 s2) || (prefix s2 s1).                  *)
(*       * suffix s1 s2 <=> s1 is a suffix of s2.                             *)
(*        ssuffix s1 s2 <=> s1 is a strict suffix of s2.                      *)
(*      suffcompa s1 s2 <=> s1 and s2 are suffix comparable.                  *)
(*        * infix s1 s2 <=> s1 is a factor of s2.                             *)
(*         sinfix s1 s2 <=> s1 is a strict factor of s2.                      *)
(*       infcompa s1 s2 <=> s1 and s2 are factor comparable.                  *)
(*         border s1 s2 <=> s1 is a border of s2.                             *)
(*        sborder s1 s2 <=> s1 is a strict border of s2.                      *)
(*                                                                            *)
(*              pow k u == the k-th power of u.                               *)
(*                      := flatten (nseq k u).                                *)
(*             powb k u <=> u is a k-th power.                                *)
(*           pow_of u v <=> u is a power of v.                                *)
(*           period u p <=> u is p-periodic.                                  *)
(*                      := (0 < p) && (u <=p ((take p u) ++ u)).              *)
(*       fullperiod u p <=> p is a full period of u.                          *)
(*                      := (p %| |u|`) && period u p.                         *)
(*         size_proot u == the size of the primitive root of u.               *)
(*                      := (find (fullperiod u) (iota 1 |u|`)).+1.            *)
(*              proot u == the primitive root of u.                           *)
(*                      := take (size_proot u) u.                             *)
(******************************************************************************)

From mathcomp Require Import boot algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Declare Scope finWord_scope.
Delimit Scope finWord_scope with fW.
Local Open Scope finWord_scope.

Notation "| u |`" := (size u) (format "| u |`", at level 0) : finWord_scope.




Section SomeHelp.

Lemma ltn_addl n m : (n < n + m) = (0 < m).
Proof.
apply/idP/idP; first by rewrite -{1}[n]addn0 ltn_add2l.
by rewrite -(ltn_add2l n) addn0.
Qed.

Lemma eqn_addl n m : (n == n + m) = (m == 0).
Proof. by elim: n => // n' ?; rewrite addSn eqSS. Qed.

End SomeHelp.




Notation "u <=p v" := (prefix u v) (at level 70, no associativity) : finWord_scope.
Notation "u <=s v" := (suffix u v) (at level 70, no associativity) : finWord_scope.
Notation "u <=f v" := (infix u v) (at level 70, no associativity) : finWord_scope.

Definition prefcompa (T : eqType) (s1 s2 : seq T) := (s1 <=p s2) || (s2 <=p s1).
Notation "s1 ><p s2" := (prefcompa s1 s2) (at level 70, no associativity) : finWord_scope.

Definition suffcompa (T : eqType) (s1 s2 : seq T) := (s1 <=s s2) || (s2 <=s s1).
Notation "s1 ><s s2" := (suffcompa s1 s2) (at level 70, no associativity) : finWord_scope.

Definition sprefix (T : eqType) (s1 s2 : seq T) := (s1 <=p s2) && (|s1|` < |s2|`).
Notation "s1 <p s2" := (sprefix s1 s2) (at level 70, no associativity) : finWord_scope.

Definition ssuffix (T : eqType) (s1 s2 : seq T) := (s1 <=s s2) && (|s1|` < |s2|`).
Notation "s1 <s s2" := (ssuffix s1 s2) (at level 70, no associativity) : finWord_scope.

Definition infcompa (T : eqType) (s1 s2 : seq T) := (s1 <=f s2) || (s2 <=f s1).
Notation "u ><f v" := (infcompa u v) (at level 70, no associativity) : finWord_scope.

Definition sinfix (T : eqType) (s1 s2 : seq T) := (s1 <=f s2) && (|s1|` < |s2|`).
Notation "s1 <f s2" := (sinfix s1 s2) (at level 70, no associativity) : finWord_scope.

Definition border (T : eqType) (s1 s2 : seq T) := (s1 <=p s2) && (s1 <=s s2).
Notation "s1 <=b s2" := (border s1 s2) (at level 17, no associativity) : finWord_scope.

Definition sborder (T : eqType) (s1 s2 : seq T) := (s1 <=b s2) && (|s1|` < |s2|`).
Notation "s1 <b s2" := (sborder s1 s2) (at level 17, no associativity) : finWord_scope.

Section PrefixSuffixInfixBorder.

Variable T : eqType.

Implicit Types (n : nat) (s : seq T).

Lemma prefix_catl_leq s s1 s2 :
  |s1|` <= |s2|` -> s1 <=p s2 ++ s ->
  s1 <=p s2.
Proof. by move=> ?; rewrite !prefixE takel_cat. Qed.

Lemma prefcompa_refl : reflexive (@prefcompa T).
Proof. by move=> s; rewrite /prefcompa prefix_refl. Qed.

Lemma eq_pcmp_size s1 s2 : |s1|` = |s2|` -> (s1 == s2) = (s1 ><p s2).
Proof.
move=> eqs12. apply/idP/idP; first by move/eqP => ->; exact: prefcompa_refl.
wlog Hpref: s1 s2 eqs12 / (s1 <=p s2). move=> Hwlog prefcompa12.
  case/orP: prefcompa12 => [pref12 | pref21].
    by rewrite Hwlog // /prefcompa pref12.
  by rewrite eq_sym Hwlog // /prefcompa pref21.
move/prefixP: Hpref eqs12 => [t -> /eqP +] _.
by rewrite size_cat eqn_addl size_eq0 => /eqP->; rewrite cats0.
Qed.

Lemma sprefixE s1 s2 : (s1 <p s2) = (s1 <=p s2) && (|s1|` < |s2|`). Proof. by []. Qed.

Lemma eq_sprefix s1 s2 : |s1|` < |s2|` -> (s1 <p s2) = (s1 <=p s2).
Proof. by rewrite sprefixE andbC => ->. Qed.

Lemma sprefix_irrefl : irreflexive (@sprefix T).
Proof. by move=> x; rewrite /sprefix ltnn andbF. Qed. 

Lemma sprefix_eqF s1 s2 : s1 <p s2 -> (s1 == s2) = false.
Proof. by case: (eqVneq s1 s2) => [-> |//]; rewrite sprefix_irrefl. Qed.

Lemma sprefix0s s : ([::] <p s) = (0 < |s|`). Proof. by case: s. Qed.

Lemma sprefixs0 s : (s <p [::]) = false. Proof. by case: s. Qed.

Lemma sprefix_cons s1 s2 x y :
  ((x :: s1) <p (y :: s2)) = (x == y) && (s1 <p s2).
Proof. by rewrite /sprefix /= ltnS andbA. Qed. 

Lemma sprefix_catr s1 s1' s2 s3 :
  |s1|` = |s1'|` ->
  ((s1 ++ s2) <p (s1' ++ s3)) = (s1 == s1') && (s2 <p s3).
Proof. by move=> eqsize; rewrite /sprefix prefix_catr // !size_cat eqsize ltn_add2l andbA. Qed.  

Lemma sprefix_sprefix s1 s2 : 0 < |s2|` -> (s1 <p (s1 ++ s2)).
Proof. by rewrite /sprefix prefix_prefix size_cat -{1}[|s1|`]addn0 ltn_add2l. Qed.

Lemma sprefixP s1 s2 : reflect (exists2 s2', s2 = s1 ++ s2' & 0 < |s2'|`) (s1 <p s2).
Proof.
rewrite /sprefix; apply: (iffP idP); last first.
  by move=> [w ->] ?; rewrite prefix_prefix size_cat ltn_addl.
move/andP => [/prefixP[w ->] lt12]. exists w; first by [].
by move: lt12; rewrite size_cat ltn_addl.
Qed.

Lemma sprefix_trans : transitive (@sprefix T).
Proof.
move=> s1 s2 s3 /andP[prefxy ltyx] /andP[? ?].
apply/andP; split; first by apply: (prefix_trans prefxy).
by apply: (ltn_trans ltyx).
Qed.

Lemma leq_sprefix s1 s2 : |s2|` <= |s1|` -> (s1 <p s2) = false.
Proof. by move=> ?; rewrite /sprefix leq_gtF // andbF. Qed.

Lemma sprefixs1 s x : (s <p [:: x]) = (s == [::]).
Proof. by case: s => [//| y s']; rewrite -size_eq0 eqn0Ngt ltn0Sn leq_sprefix. Qed.

Lemma sprefix_rcons s x : (s <p (rcons s x)).
Proof. by rewrite -cats1 sprefix_sprefix. Qed.

Lemma sprefix_take s n : n < |s|` -> ((take n s) <p s).
Proof. by move=> ltnu; rewrite /sprefix prefix_take size_take ltnu. Qed.

Lemma size_sprefix s1 s2 : (s1 <p s2) -> |s1|` < |s2|`. Proof. by move/andP=> []. Qed.

Lemma prefix_sprefix_trans s1 s2 s3 : s1 <=p s2 -> s2 <p s3 -> s1 <p s3.
Proof.
move=> pref12; move/andP => [? lt23].
apply/andP; split; first by exact: (prefix_trans pref12).
by exact: leq_ltn_trans (size_prefix pref12) lt23.
Qed.

Lemma sprefix_prefix_trans s1 s2 s3 : s1 <p s2 -> s2 <=p s3 -> s1 <p s3.
Proof.
rewrite /sprefix => [/andP [pref12 lt12] pref23].
apply/andP; split; first by exact: (prefix_trans pref12).
by exact: ltn_leq_trans lt12 (size_prefix pref23).
Qed.

Lemma sprefix_prefix_neq s1 s2 : (s1 <p s2) = (s1 <=p s2) && (s1 != s2).
Proof.
rewrite /sprefix; case: eqP => [-> | ?]; first by rewrite ltnn.
case Hpref: (s1 <=p s2) => //=; case: ltnP => //. move/size_prefix: (Hpref) => ? ?.
have /anti_leq/eq_pcmp_size: (|s1|` <= |s2|`) && (|s2|` <= |s1|`) by apply/andP.
by rewrite /prefcompa Hpref /=; move/eqP.
Qed.

Lemma suffix_catr_leq s s1 s2 : |s1|` <= |s2|` ->
  s1 <=s s ++ s2 -> s1 <=s s2.
Proof.
move=> ? ?.
by rewrite -prefix_rev (@prefix_catl_leq (rev s)) ?size_rev // -rev_cat prefix_rev.
Qed.

Lemma suffcompa_refl : reflexive (@suffcompa T).
Proof. by move=> s; rewrite /suffcompa suffix_refl. Qed.

Lemma eq_scomp_size s1 s2 : |s1|` = |s2|` -> (s1 == s2) = (s1 ><s s2).
Proof.
move=> eqs12. apply/idP/idP; first by move/eqP => ->; exact: suffcompa_refl.
wlog Hsuff : s1 s2 eqs12 / (s1 <=s s2). move=> Hwlog suffcompa12.
  case/orP: suffcompa12 => [suff12 | suff21].
    by rewrite Hwlog // /suffcompa suff12.
  by rewrite eq_sym Hwlog // /suffcompa suff21.
move/suffixP : Hsuff eqs12 => [t -> /eqP +] _.
by rewrite size_cat addnC eqn_addl size_eq0 => /eqP->.
Qed.

Lemma ssuffixE s1 s2 : (s1 <s s2) = (s1 <=s s2) && (|s1|` < |s2|`). Proof. by []. Qed.

Lemma eq_ssuffix s1 s2 : |s1|` < |s2|` -> (s1 <s s2) = (s1 <=s s2).
Proof. by rewrite ssuffixE andbC => ->. Qed.

Lemma ssuffix_irrefl : irreflexive (@ssuffix T).
Proof. by move=> x; rewrite ssuffixE ltnn andbF. Qed. 

Lemma ssuffix_eqF s1 s2 : s1 <s s2 -> (s1 == s2) = false.
Proof. by case: (eqVneq s1 s2) => [-> |//]; rewrite ssuffix_irrefl. Qed.

Lemma ssuffix0s s : ([::] <s s) = (0 < |s|`).
Proof. case: s => [//| x s']; by rewrite /ssuffix suffix0s. Qed.

Lemma ssuffixs0 s : (s <p [::]) = false. Proof. by case: s. Qed.

Lemma sprefix_rev s1 s2 : ((rev s1) <p (rev s2)) = (s1 <s s2).
Proof. by rewrite /ssuffix /sprefix !size_rev prefix_rev. Qed.

Lemma sprefix_revLR s1 s2 : ((rev s1) <p s2) =  (s1 <s (rev s2)).
Proof. by rewrite /sprefix /ssuffix prefix_revLR !size_rev. Qed.

Lemma ssuffix_rev s1 s2 : ((rev s1) <s (rev s2)) = (s1 <p s2).
Proof. by rewrite /ssuffix suffix_rev !size_rev. Qed.

Lemma ssuffix_revLR s1 s2 : ((rev s1) <s s2) = (s1 <p (rev s2)).
Proof. by rewrite /ssuffix /sprefix suffix_revLR !size_rev. Qed.

Lemma ssuffix_ssuffix s1 s2 : 0 < |s1|` -> s2 <s (s1 ++ s2).
Proof. by rewrite /ssuffix suffix_suffix size_cat -{1}[|s2|`]add0n ltn_add2r. Qed.

Lemma ssuffixP {s1 s2} :
  reflect (exists2 s2', s2 = s2' ++ s1 & 0 < |s2'|`) (s1 <s s2).
Proof. 
rewrite /ssuffix; apply: (iffP idP); last first.
  by move=> [s3 ->]; rewrite suffix_suffix size_cat addnC ltn_addl.
move/andP => [/suffixP [s3 ->]]. exists s3; first by [].
by rewrite -(ltn_addl |s1|`) addnC -size_cat.
Qed. 

Lemma ssuffix_trans : transitive (@ssuffix T).
Proof.
move=> s1 s2 s3 /andP[suffxy ltyx] /andP[? ?].
apply/andP; split; first by apply: (suffix_trans suffxy).
by apply: (ltn_trans ltyx).
Qed.

Lemma ssuffix_rcons s1 s2 x y :
  ((rcons s1 x) <s (rcons s2 y)) = (x == y) && (s1 <s s2).
Proof. by rewrite /ssuffix suffix_rcons !size_rcons ltnS andbA. Qed.

Lemma ssuffix_catl s1 s2 s3 s3' : |s3|` = |s3'|` ->
  ((s1 ++ s3) <s (s2 ++ s3')) = (s3 == s3') && (s1 <s s2).
Proof.
move=> eqs33'; rewrite /ssuffix !size_cat suffix_catl //.
by rewrite eqs33' ltn_add2r andbA.
Qed.

Lemma ssuffix_cons s x : (s <s (x :: s)).
Proof. by rewrite /ssuffix suffix_cons /= ltnS. Qed.

Lemma size_ssuffix s1 s2 : (s1 <s s2) -> |s1|` < |s2|`. Proof. by move/andP=> []. Qed. 

Lemma suffix_ssuffix_trans s1 s2 s3 : s1 <=s s2 -> s2 <s s3 -> s1 <s s3.
Proof.
move=> suff12 /andP[? lt23].
apply/andP; split; first by exact: (suffix_trans suff12).
by exact: leq_ltn_trans (size_suffix suff12) lt23.
Qed.

Lemma ssuffix_suffix_trans s1 s2 s3 : s1 <s s2 -> s2 <=s s3 -> s1 <s s3.
rewrite /ssuffix => [/andP [suff12 lt12] suff23].
apply/andP; split; first by exact: (suffix_trans suff12).
by exact: ltn_leq_trans lt12 (size_suffix suff23).
Qed.

Lemma ssuffix_suffix_neq s1 s2 : (s1 <s s2) = (s1 <=s s2) && (s1 != s2).
Proof.
rewrite /ssuffix; case: eqP => [-> | ?]; first by rewrite ltnn.
case Hsuff: (s1 <=s s2) => //=. case: ltnP => //. move/size_suffix: (Hsuff) => ? ?.
have/anti_leq/eq_scomp_size: (|s1|` <= |s2|`) && (|s2|` <= |s1|`) by apply/andP.
by rewrite /suffcompa Hsuff /=; move/eqP.
Qed.

Lemma infcompa_refl : reflexive (@infcompa T).
Proof. by move=> s; rewrite /infcompa infix_refl. Qed.

Lemma eq_infcompa_size s1 s2 : |s1|` = |s2|` -> (s1 == s2) = (s1 ><f s2).
Proof.
move=> eqs12. apply/idP/idP; first by move/eqP => ->; exact: infcompa_refl.
wlog Hinf : s1 s2 eqs12 / (s1 <=f s2). move=> Hwlog infcompa12.
  case/orP: infcompa12 => [inf12 | inf21].
    by rewrite Hwlog // /infcompa inf12.
  by rewrite eq_sym Hwlog // /infcompa inf21.
move/infixP : Hinf eqs12 => [s [s' ->]]. move/eqP.
rewrite !size_cat addnA -{1}[|s|` + _]addnC -addnA eqn_addl // addn_eq0.
by rewrite !size_eq0 => /andP[/eqP -> /eqP ->] /=; rewrite cats0.
Qed.

Definition sinfix_index s1 s2 :=
  if |s1|` < |s2|` then infix_index s1 s2 else |s2|`.+1.

Lemma sinfixE s1 s2 : (s1 <f s2) = (s1 <=f s2) && (|s1|` < |s2|`). Proof. by []. Qed.

Lemma eq_sinfix s1 s2 : |s1|` < |s2|` -> (s1 <f s2) = (s1 <=f s2).
Proof. by rewrite sinfixE andbC => ->. Qed.

Lemma leq_sinfix s1 s2 : |s2|` <= |s1|` -> (s1 <f s2) = false.
Proof. by move=> ?; rewrite /sinfix leq_gtF // andbF. Qed.

Lemma sinfix0s s : ([::] <f s) = (0 < |s|`). Proof. by case: s. Qed.

Lemma sinfixs0 s : (s <f [::]) = false. Proof. by case: s. Qed.

Lemma sinfix_neq s1 s2 : s1 <f s2 -> s1 != s2.
Proof. 
by move/andP=> [_ lt12]; apply: contraTneq lt12 => ->; rewrite ltnn.
Qed.

Lemma sinfix_cons x s1 s2 : s1 <=f s2 -> s1 <f (x :: s2).
Proof.
rewrite /sinfix => inf12. move/size_infix: (inf12).
by rewrite -{1}cat1s infix_catl.
Qed.

Lemma sinfix_consl s1 y s2 :
  sinfix s1 (y :: s2) = sprefix s1 (y :: s2) || infix s1 s2.
Proof.
apply/idP/idP. rewrite /sinfix infix_consl => /andP[/orP Ha lt1y2].
case: Ha => [Hc | Hd]; first by rewrite /sprefix lt1y2 Hc. by rewrite Hd orbT.
move/orP=> [+ | ?]; last first. by rewrite sinfix_cons.
by rewrite /sprefix/sinfix => /andP[/prefixW -> ->].
Qed.

Lemma sinfix_indexss s : |s|` < sinfix_index s s.
Proof. by rewrite /sinfix_index ltnn ltnSn. Qed. 

Lemma sinfix_index_le s1 s2 : sinfix_index s1 s2 <= (size s2).+1.
Proof. by rewrite /sinfix_index; case: ifP => //= _; by exact: infix_index_le. Qed.

Lemma sinfixTindex s1 s2 : (sinfix_index s1 s2 <= |s2|`) = sinfix s1 s2.
Proof.
rewrite /sinfix_index; case: ltnP => [? | ?].
  by rewrite eq_sinfix // infixTindex.
by rewrite leq_sinfix // ltnn.
Qed.

Lemma sinfix_index0s s : 0 < |s|` -> sinfix_index [::] s = 0. Proof. by case: s. Qed.

Lemma sinfix_indexs0 s : sinfix_index s [::] = 1. Proof. by case: s. Qed.

Lemma sinfix_irrefl s : irreflexive (@sinfix T).
Proof. by move=> x; rewrite /sinfix ltnn andbF. Qed.

Lemma sinfixPn s1 s2 :
  reflect (sinfix_index s1 s2 = |s2|`.+1) (~~ (s1 <f s2)).
Proof.
rewrite -sinfixTindex -ltnNge. apply: (iffP idP) => [lts2 | ->//].
by apply/eqP; rewrite eqn_leq lts2 sinfix_index_le.
Qed.

Lemma sprefixW s1 s2 : s1 <p s2 -> s1 <f s2.
Proof. by rewrite /sprefix/sinfix => /andP[? ?]; rewrite prefixW. Qed.

Lemma ssuffixW s1 s2 : s1 <s s2 -> s1 <f s2.
Proof. by rewrite /ssuffix/sinfix => /andP[? ?]; rewrite suffixW. Qed.

Lemma sprefix_sinfix s1 s2 : 0 < |s2|` -> sinfix s1 (s1 ++ s2).
Proof. by move=> ?; rewrite sprefixW// sprefix_sprefix. Qed.

Lemma ssuffix_sinfix s1 s2 : 0 < |s1|` -> sinfix s2 (s1 ++ s2).
Proof. by move=> ?; rewrite ssuffixW// ssuffix_ssuffix. Qed.
Hint Resolve suffix_infix : core.

Lemma sinfix_sinfix s1 s2 s3 : (0 < |s1|`) || (0 < |s3|`) ->
  sinfix s2 (s1 ++ s2 ++ s3).
Proof.
elim: s1 => [/orP[// | lt0s3] | x s1' ? ?]; first by exact: sprefix_sinfix.
by rewrite /sinfix !size_cat infix_infix /= addnC -addnA ltn_addl addnS.
Qed.
Hint Resolve infix_infix : core.

Lemma sinfixP s1 s2 :
  reflect (exists s s', s2 = s ++ s1 ++ s' /\ (|s1|` < |s2|`)) (s1 <f s2).
Proof.
rewrite /sinfix; apply: (iffP idP); last first.
  move=> [s [s' [-> ?]]]; apply/andP; split=>//.
move/andP=> [inf12 ?]; set k := infix_index s1 s2.
exists (take k s2), (drop (size s1 + k) s2).
split=>//. move: inf12; rewrite infixE => /eqP{1}<-.
by rewrite -drop_drop -/k !cat_take_drop.
Qed.

Lemma size_sinfix s1 s2 : s1 <f s2 -> |s1|` < |s2|`. Proof. by move/andP=> []. Qed. 

Lemma sinfix_rev s1 s2 : ((rev s1) <f (rev s2)) = (s1 <f s2).
Proof.
gen have sr : s1 s2 / sinfix s1 s2 -> sinfix (rev s1) (rev s2); last first.
  by apply/idP/idP => /sr; rewrite ?revK.
rewrite /sinfix !size_rev => /andP[/infixP[s [s' ->]] ->].
by rewrite andbC /= !rev_cat -catA.
Qed.

Lemma sinfix_trans : transitive (@sinfix T).
Proof.
move=> s1 s2 s3 /sinfixP[s1' [s1'' [def_s lt1s]]] /sinfixP[s3' [s3'' [def_s2 ?]]].
rewrite /sinfix (ltn_trans lt1s) // andbC /=. 
by apply/infixP; exists (s3' ++ s1'),(s1'' ++ s3''); rewrite def_s2 def_s -!catA.
Qed.

Lemma sinfix_revLR s1 s2 : ((rev s1) <f s2) = (s1 <f (rev s2)).
Proof. by rewrite -sinfix_rev revK. Qed.

Lemma sinfix_rconsl s1 s2 y :
  (s1 <f (rcons s2 y)) = (s1 <s (rcons s2 y)) || (s1 <=f s2).
Proof.
rewrite -sinfix_rev rev_rcons sinfix_consl.
by rewrite -rev_rcons sprefix_rev infix_rev.
Qed.

Lemma sinfix_cons2 s x : s <f (x :: s).
Proof. by rewrite -cat1s ssuffix_sinfix. Qed.

Lemma sinfixs1 s x : (s <f [:: x]) = (s == [::]).
Proof. by case: s => [//| y s']; rewrite -size_eq0 /= eqn0Ngt ltn0Sn /= leq_sinfix. Qed.

Lemma infix_sinfix_trans s1 s2 s3 : s1 <=f s2 -> s2 <f s3 -> s1 <f s3.
Proof.
move=> inf12 /andP[? lt23].
apply/andP; split; first by exact: (infix_trans inf12).
by exact: leq_ltn_trans (size_infix inf12) lt23.
Qed.

Lemma sinfix_infix_trans s1 s2 s3 : s1 <f s2 -> s2 <=f s3 -> s1 <f s3.
rewrite /sinfix => [/andP [inf12 lt12] inf23].
apply/andP; split; first by exact: (infix_trans inf12).
by exact: ltn_leq_trans lt12 (size_infix inf23).
Qed.

Lemma cons2_sinfix s1 s2 x : ((x :: s1) <f (x :: s2)) -> (s1 <f s2).
Proof.
rewrite /sinfix /= => /andP[infx1x2 ltx1x2].
by apply/andP; split=>//; apply: (cons2_infix infx1x2). 
Qed.

Lemma rcons2_sinfix s1 s2 x : (rcons s1 x) <f (rcons s2 x) -> s1 <f s2.
Proof. by rewrite -sinfix_rev !rev_rcons => /cons2_sinfix; rewrite sinfix_rev. Qed.

Lemma catr2_sinfix s s1 s2 : (s ++ s1) <f (s ++ s2) -> s1 <f s2.
Proof. by elim: s => //= x s IHs /cons2_sinfix. Qed.

Lemma catl2_sinfix s s1 s2 : (s1 ++ s) <f (s2 ++ s) -> s1 <f s2.
Proof. by rewrite -sinfix_rev !rev_cat => /catr2_sinfix; rewrite sinfix_rev. Qed.

Lemma sprefix_sinfix_trans s2 s1 s3 :
  s1 <p s2 -> s2 <f s3 -> s1 <f s3.
Proof. by move=> /sprefixW/sinfix_trans; apply. Qed.

Lemma ssuffix_sinfix_trans s2 s1 s3 :
  s1 <s s2 -> s2 <f s3 -> s1 <f s3.
Proof. by move=> /ssuffixW/sinfix_trans; apply. Qed.

Lemma sinfix_sprefix_trans s2 s1 s3 :
  s1 <f s2 -> s2 <p s3 -> s1 <f s3.
Proof. by move=> + /sprefixW; apply: sinfix_trans. Qed.

Lemma sinfix_ssuffix_trans s2 s1 s3 :
  s1 <f s2 -> s2 <s s3 -> s1 <f s3.
Proof. by move=> + /ssuffixW; apply: sinfix_trans. Qed.

Lemma sprefix_ssuffix_trans s2 s1 s3 :
  s1 <p s2 -> s2 <s s3 -> s1 <f s3.
Proof. by move=> /sprefixW + /ssuffixW +; apply: sinfix_trans. Qed.

Lemma ssuffix_sprefix_trans s2 s1 s3 :
  s1 <s s2 -> s2 <p s3 -> s1 <f s3.
Proof. by move=> /ssuffixW + /sprefixW +; apply: sinfix_trans. Qed.

Lemma sinfix1s s x : ([:: x] <f s) = (x \in s) && (1 < |s|`).
Proof. by rewrite /sinfix infix1s. Qed.

Lemma sprefix1s s x : [:: x] <p s -> (x \in s) && (1 < |s|`).
Proof. by rewrite /sprefix /= => /andP[/prefix1s -> ->]. Qed.

Lemma ssuffix1s s x : [:: x] <s s -> (x \in s) && (1 < |s|`).
Proof. by rewrite /ssuffix /= => /andP[/suffix1s -> ->]. Qed.

Lemma sinfix_rcons s x : s <f (rcons s x).
Proof. by rewrite -cats1 sprefix_sinfix. Qed.

Lemma ssuffix_drop s i : 0 < i -> 0 < |s|` -> (drop i s) <s s.
Proof. by rewrite /ssuffix suffix_drop size_drop ltn_subrL => -> ->. Qed.

Lemma sinfix_take s i : i < |s|` -> (take i s) <f s.
Proof. by rewrite /sinfix infix_take size_take => ltis; rewrite !ltis. Qed.

Lemma sinfix_drop s i : 0 < i -> 0 < |s|` -> (drop i s) <f s.
Proof. by rewrite /sinfix infix_drop size_drop ltn_subrL => -> ->. Qed.

Lemma consr_sinfix s1 s2 x : 1 < |s2|` -> (x :: s1) <f s2 -> [:: x] <f s2.
Proof.
rewrite /sinfix => ? /andP [infx12 ?]. apply/andP; split=>//.
by apply: (consr_infix infx12).
Qed.

Lemma consl_sinfix s1 s2 x : |s1|` < |s2|` -> (x :: s1) <f s2 -> s1 <f s2.
Proof. 
rewrite /sinfix => ? /andP [infx12 ?]. apply/andP; split=>//.
by apply: (consl_infix infx12).
Qed.

Lemma sinfix_infix_neq s1 s2 : (s1 <f s2) = (s1 <=f s2) && (s1 != s2).
Proof.
rewrite /sinfix; case: eqP => [-> | ?]; first by rewrite ltnn.
case Hpref: (s1 <=f s2) => //. case: ltnP => //. move/size_infix: (Hpref) => ? ?.
have/anti_leq/eq_infcompa_size: (|s1|` <= |s2|`) && (|s2|` <= |s1|`) by apply/andP.
by rewrite /infcompa Hpref /=; move/eqP.
Qed.

Lemma borderE s1 s2 : (s1 <=b s2) = (s1 <=p s2) && (s1 <=s s2). Proof. by []. Qed. 

Lemma border_prefix s1 s2 : s1 <=b s2 -> s1 <=p s2. Proof. by move/andP=> []. Qed.

Lemma border_suffix s1 s2 : s1 <=b s2 -> s1 <=s s2. Proof. by move/andP=> []. Qed.

Lemma borderW s1 s2 : s1 <=b s2 -> s1 <=f s2.
Proof. by move/andP=> [/prefixW ? _]. Qed.

Lemma border0s s : [::] <=b s.
Proof. by rewrite borderE prefix0s suffix0s. Qed.

Lemma borders0 s : (s <=b [::]) = (s == [::]). Proof. by case: s. Qed.

Lemma border_refl s : s <=b s.
Proof. by rewrite borderE prefix_refl suffix_refl. Qed.

Lemma border_border s1 s2 : s1 <=b (s1 ++ s2 ++ s1).
Proof. by rewrite borderE prefix_prefix catA suffix_suffix. Qed.

Lemma border_trans : transitive (@border T).
Proof.
move=> s1 s2 s3 /andP [pref12 suff12] /andP [? ?].
apply/andP; split; first by exact: (prefix_trans pref12).
by exact: (suffix_trans suff12).
Qed.

Lemma borders1 s x : (s <=b [:: x]) = (s == [::]) || (s == [:: x]).
Proof.
apply/idP/idP; first by case: s => // a s' /andP [? _].
by case/orP=> /eqP -> //; exact: border_refl.
Qed.

Lemma size_border s1 s2 : s1 <=b s2 -> |s1|` <= |s2|`.
Proof. by move/andP=> [/size_prefix ? _]. Qed.

Lemma borderP s1 s2 :
  reflect (exists s s', (s2 = s1 ++ s) /\ (s2 = s' ++ s1)) (s1 <=b s2).
Proof.
rewrite borderE; apply/(iffP idP).
  by move/andP=> [/prefixP [s +] /suffixP [s' +]]; exists s, s'.
by case=> s [s' [{2}-> ->]]; rewrite prefix_prefix suffix_suffix.
Qed.

Lemma disjborderP s1 s2 : |s1|`.*2 <= |s2|` ->
  reflect (exists s, s2 = s1 ++ s ++ s1) (s1 <=b s2).
Proof. 
move=> leq12. apply/(iffP idP); last first. 
  by case=> s ->; rewrite border_border.
case/andP=> /prefixP [s eqs2].
move: leq12; rewrite eqs2 size_cat -addnn leq_add2l => leqs1s suff.
by have /suffixP[s' ->] := suffix_catr_leq leqs1s suff; exists s'.
Qed.

Lemma border_rev s1 s2 : (rev s1 <=b rev s2) = (s1 <=b s2).
Proof. by rewrite !borderE prefix_rev suffix_rev andbC. Qed.

Lemma sborderE s1 s2 : (s1 <b s2) = (s1 <=b s2) && (|s1|` < |s2|`). Proof. by []. Qed.

Lemma sborder_sprefix_ssuffix s1 s2 : (s1 <b s2) = (s1 <p s2) && (s1 <s s2).
Proof. by rewrite sborderE borderE -[|s1|` < |s2|`]andbb !andbA andbAC -sprefixE. Qed.

Lemma sborder_eqF s1 s2 : s1 <b s2 -> (s1 == s2) = false.
Proof. by rewrite sborder_sprefix_ssuffix => /andP [/sprefix_eqF ->]. Qed.

Lemma eq_sborder s1 s2 : |s1|` < |s2|` -> (s1 <b s2) = (s1 <=b s2).
Proof. by rewrite sborderE borderE andbC => ->. Qed.

Lemma sborder0s s : ([::] <b s) = (0 < |s|`).
Proof. by case: s => // a s'; rewrite sborderE ltn0Sn border0s. Qed.

Lemma sborders0 s : s <b [::] = false. Proof. by case: s. Qed.

Lemma sborderW s1 s2 : s1 <b s2 -> s1 <f s2.
Proof. by rewrite sborder_sprefix_ssuffix => /andP [/sprefixW ? _]. Qed.

Lemma sborder_irrefl : irreflexive (@sborder T).
Proof. by move=> s; rewrite sborderE ltnn andbF. Qed.

Lemma disjsborderP s1 s2 : |s1|`.*2 < |s2|` ->
  reflect (exists s, s2 = s1 ++ s ++ s1) (s1 <b s2).
Proof. 
move=> lt112. have ?: |s1|` < |s2|`.
  by rewrite (leq_ltn_trans _ lt112) // -addnn leq_addr.
apply/(iffP idP).
  by rewrite eq_sborder // => /disjborderP; apply; rewrite ltnW.
by rewrite eq_sborder //; move=> [s2' ->]; rewrite border_border.
Qed.

Lemma sborder_trans : transitive (@sborder T).
Proof.
move=> s1 s2 s3 /andP[bord12 lt21] /andP[? ?].
apply/andP; split; first by apply: (border_trans bord12).
by apply: (ltn_trans lt21).
Qed.

Lemma border_sborder_trans s1 s2 s3 : s1 <=b s2 -> s2 <b s3 -> s1 <b s3.
Proof.
move=> bord12 /andP[? lt23].
apply/andP; split; first by exact: (border_trans bord12).
by exact: leq_ltn_trans (size_border bord12) lt23.
Qed.

Lemma sborder_border_trans s1 s2 s3 : s1 <b s2 -> s2 <=b s3 -> s1 <b s3.
rewrite sborderE => [/andP[bord12 lt12] bord23].
apply/andP; split; first by exact: (border_trans bord12).
by exact: ltn_leq_trans lt12 (size_border bord23).
Qed.

End PrefixSuffixInfixBorder.




Definition pow (T : eqType) (k : nat) (u : seq T) := flatten (nseq k u).
Notation "u ^ k" := (pow k u) (at level 30, right associativity) : finWord_scope.

Section PowerPeriodRoot.

Variable T : eqType.

Implicit Types (k m n : nat) (u v : seq T).

Local Abbreviation eps := ([::] : seq T).

Lemma powE u k : u ^ k = flatten (nseq k u). Proof. by []. Qed.

Lemma pow0k k : eps ^ k = eps. Proof. by elim: k => //. Qed.

Lemma powu0 u : u ^ 0 = eps. Proof. by rewrite powE. Qed.

Lemma pow1 u : u ^ 1 = u. Proof. by rewrite powE /= cats0. Qed.

Lemma powD u n m : u ^ n ++ u ^ m = u ^ (n + m).
Proof. by rewrite !powE -flatten_cat nseqD. Qed.

Lemma powC u n m : u ^ n ++ u ^ m = u ^ m ++ u ^ n.
Proof. by rewrite !powD addnC. Qed.

Lemma powSkr u k : u ^ k.+1 = u ++ u ^ k.
Proof. by rewrite -{1}[k]add0n -addSn -powD pow1. Qed.

Lemma cat_powC u k : u ^ k ++ u = u ++ u ^ k.
Proof. by rewrite -powSkr -{2}[u]pow1 powD addn1. Qed.  

Lemma powM u n m : (u ^ n) ^ m = u ^ (n * m).
Proof.
elim: m => [//| m' IHm']; first by rewrite powE muln0 /=.
by rewrite powSkr -cat_powC mulnSr -powD IHm'.
Qed.

Lemma size_pow u k : |u ^ k|` = k * |u|`.
Proof.
elim: k => [//| k' IHk'].
by rewrite -addn1 -powD pow1 size_cat /= IHk' mulnDl mul1n.
Qed.

Lemma eq_pow2l u n m : 0 < |u|` -> (u ^ n == u ^ m) = (n == m).
Proof.
move=> ?. apply/idP/idP; last first. by move/eqP=> ->.
by move/eqP/(congr1 size)/eqP; rewrite !size_pow eqn_pmul2r.
Qed.

Lemma eq_pow2r u v n : (u ^ n.+1 == v ^ n.+1) = (u == v).
Proof.
apply/idP/idP=> [equv_pow | /eqP -> //].
have ?: 0 < n.+1 by rewrite lt0n.
have/eqP ?: |u|` == |v|`. move/eqP/(congr1 size)/eqP : (equv_pow).
  by rewrite !size_pow eqn_pmul2l.
by move : equv_pow; rewrite !powSkr eqseq_cat // => /andP[].
Qed. 

Definition powb u k := (take (|u|` %/ k) u) ^ k == u.

Lemma powb0k k : powb eps k. Proof. by rewrite /powb /= pow0k. Qed. 

Lemma powbP u k : reflect (exists v, u = v ^ k.+1) (powb u k.+1).
Proof.
rewrite /powb.
apply: (iffP idP) => [/eqP ?| [v->]]; first by exists (take (|u|` %/ k.+1) u).
by rewrite size_pow mulKn // powSkr take_size_cat.
Qed.

Lemma dvd_powb u k : powb u k -> k %| |u|`.
Proof.
case: k u => [| k'] [| x u'] // => /powbP [v ->].
by rewrite size_pow dvdn_mulr.
Qed.

Definition pow_of u v := v ^ (|u|` %/ |v|`) == u.

Lemma pow_ofP u v : reflect (exists k, u = v ^ k) (pow_of u v).
Proof.
rewrite /pow_of.
apply: (iffP idP) => [/eqP/esym H| [k->]]; first by exists (|u|` %/ |v|`).
case E: |v|` => [| s]. move/size0nil: E => ->.
  by rewrite size_pow !pow0k.
by rewrite size_pow E mulnK.
Qed.

Lemma pow_of_trans u v w : pow_of u v -> pow_of v w -> pow_of u w.
Proof.
move=> /pow_ofP[k ->] /pow_ofP[k' ->]; apply/pow_ofP.
by exists (k'*k); rewrite -powM.
Qed.

Lemma dvd_pow_of u v : pow_of u v -> |v|` %| |u|`.
Proof. by move/pow_ofP=> [k ->]; rewrite size_pow dvdn_mull. Qed.

Lemma prefix_pow_leq u m n : n <= m -> u ^ n <=p u ^ m.
Proof. by move/subnKC=> <-; rewrite -powD prefix_catl // prefix_refl. Qed.

Lemma prefix_pow u k : u <=p u ^ k.+1.
Proof. by rewrite powSkr prefix_catl // prefix_refl. Qed.

Lemma prefix_pow_trans u v k : u <=p v -> u <=p v ^ k.+1.
Proof. by move=> prefuv; rewrite (prefix_trans prefuv) // prefix_pow. Qed.

Lemma suffix_pow_leq u m n : n <= m -> u ^ n <=s u ^ m.
Proof. by move=> leqnm; rewrite -(subnKC leqnm) -powD powC suffix_catr // suffix_refl. Qed.

Lemma suffix_pow u k : u <=s u ^ k.+1.
Proof. by rewrite powSkr -cat_powC suffix_catr // suffix_refl. Qed.

Lemma suffix_pow_trans u v k : u <=s v -> u <=s v ^ k.+1.
Proof. by move=> suffuv; rewrite (suffix_trans suffuv) // suffix_pow. Qed.

Definition period u p := (0 < p) && (u <=p ((take p u) ++ u)).

Lemma periodE p u : period u p = (0 < p) && (u <=p ((take p u) ++ u)). Proof. by []. Qed.

Lemma period_size u : 0 < |u|` -> period u |u|`.
Proof.
have ? := prefix_refl u.
by rewrite periodE take_size prefix_catl // => ->.
Qed.

Lemma period0u u : period u 0 = false. Proof. by []. Qed.

Lemma period0p p : 0 < p -> period eps p.
Proof. by rewrite periodE prefix0s => ->. Qed.

Lemma period_dropE p u :
  period u p = (0 < p) && (drop p u == take (|u|` - p) u).
Proof.
rewrite periodE -{1}(cat_take_drop p u) prefix_catr // eqxx.
by rewrite prefixE size_drop eq_sym.
Qed.

Lemma period_borderE p u : p <= |u|` ->
  period u p = (0 < p) && (take (|u|` - p) u <=b u).
Proof.
rewrite period_dropE; case E: (0 < p) => //= ?.
rewrite borderE prefix_take suffixE size_take.
rewrite ltn_subrL E (ltn_leq_trans E) //=.
by rewrite -addBnA // subnn add0n.
Qed.

Lemma periodP u p :
  reflect (0 < p /\ forall i x0, i + p < |u|` -> nth x0 u i = nth x0 u (i + p))
  (period u p).
Proof.
rewrite period_dropE; apply/(iffP idP).
  move/andP=> [-> /eqP prefutake]; split=>// i x0.
  move=> ?. have H_lt : i < |u|` - p by rewrite ltn_subRL addnC.
  by rewrite -(nth_take x0 H_lt) -prefutake nth_drop addnC.
move: u => [| a u'] [lt0p eq_nth] //=; first by rewrite eqxx andbT.
rewrite lt0p /=; apply/eqP/(@eq_from_nth _ a).
  by rewrite size_drop size_take ltn_psubLR // addnC ltn_addl lt0p.
move=> i; rewrite size_drop => ?.
have ?: i + p < |a :: u'|` by rewrite -addnC -ltn_subRL.
by rewrite nth_drop nth_take // addnC; apply/esym/eq_nth.
Qed. 

Lemma period_size_pow u k : 0 < |u|` -> period (u ^ k.+1) |u|`.
Proof.
move=> lt0u; rewrite periodE lt0u {2}powSkr takel_cat // take_size.
by rewrite -cat_powC prefix_catl // prefix_refl.
Qed.

Lemma period_drop u p : period u p -> period (drop p u) p.
Proof.
case: u => [//| a u'] /periodP [? periodpu].
apply/periodP; split => // i x0.
rewrite !nth_drop size_drop /= ltn_subRL addnC [in LHS]addnC.
by have := (periodpu (i + p) x0).
Qed.

Lemma period_muln u p n : period u p -> period u (p * n.+1).
Proof.
elim: n => [| n' IH periodpu]; first by rewrite muln1.
have {}IH:= IH periodpu. apply/periodP.
move: IH => /periodP [lt0pSn' {}IH].
split. { by rewrite (ltn_leq_trans lt0pSn') // [_ * _.+2]mulnSr leq_addr. } 
move=> i x0; rewrite mulnSr addnA => Hb.
move/periodP: periodpu => [_ H]. move: (H (i + p * n'.+1) x0 Hb) => <- {H}.
by rewrite IH // (leq_ltn_trans _ Hb) // leq_addr.
Qed.

Lemma nth_period_muln k p m u x0 :
  k + m * p < |u|` -> period u p ->
  nth x0 u k = nth x0 u (k + m * p).
Proof.
case: m => [| m' ltkSmpu periodpu]; first by rewrite mul0n addn0.
have Ha: 0 < m'.+1 * p by move/andP: periodpu => [lt0p _]; rewrite muln_gt0 lt0p ltn0Sn.
move: k x0 ltkSmpu.
set eq_nth := forall k x0, k + m'.+1 * p < |u|` -> nth x0 u k = nth x0 u (k + m'.+1 * p).
suff : 0 < m'.+1 * p /\ eq_nth by case.
by apply/periodP; rewrite mulnC period_muln.
Qed.

(* can it be generalized ? *)
Lemma period_cat u v p : p %| |u|` ->
  take p u = take p v ->
  period v p -> period u p ->
  period (u ++ v) p.
Proof.
move=> dvdpu takeuv /periodP [lt0p nthv] /periodP [_ nthu].
apply/(periodP). split => // i x0 ltipuv.
rewrite nth_cat. case: ifP => [ltiu | ?]; last first.
  have lequi: |u|` <= i by rewrite leqNgt negbT.
  have ?: |u|` <= i + p by rewrite (leq_trans lequi) // leq_addr.
  rewrite nth_cat leqNgt -addSn ltn_addr //= -addnBAC // (nthv (i - |u|`)) //.
  by rewrite addnBAC // ltn_subLR // -size_cat.
rewrite nth_cat. case: ifP=> [ltipuT | +]; first by exact: (nthu _ x0 ltipuT).
move/negbT. rewrite -leqNgt => ?.
have ?: i + p - |u|` < p by rewrite ltn_subLR // ltn_add2r.
rewrite -[in RHS](@nth_take p) // -takeuv nth_take //.
move/dvdnP: dvdpu => [k size_u]; rewrite size_u.
have eqi: i = (i + p - k * p) + (k - 1) * p.
  have : 0 < |u|` by apply/(leq_ltn_trans (leq0n i)).
  rewrite size_u muln_gt0 => /andP[? _]. 
  have ?: p <= k * p by rewrite leq_pmull.
  have ?: k * p <= i + p by rewrite -size_u.
  by rewrite mulnBl mul1n addnBA // subnK // addnK.
rewrite {1}eqi; apply/sym_eq/nth_period_muln.
{ by rewrite -eqi. } by apply/periodP.
Qed.

(* hypothesis needs to be replaced by fullperiod *)
Lemma period_pow u p k : p %| |u|` -> period u p -> period (u ^ k.+1) p.
Proof.
elim: k => [| k' +]; first by rewrite pow1.
case E: |u|` => [| s]; first by move/eqP: E; rewrite size_eq0 => /eqP ->. 
rewrite [u^k'.+2]powSkr -cat_powC -E. set (v := u ^ k'.+1) => IH ? ?.
have ?: period v p by apply IH.
have ?: take p v = take p u by rewrite /v powSkr takel_cat// dvdn_leq// E ltn0Sn.
have ?: p %| |v|` by rewrite /v size_pow dvdn_mull.
by apply: (period_cat).
Qed.

Lemma nth_take_pow_mod u k p x0 i :
  p <= |u|` ->
  i < k * p ->
  nth x0 (take p u ^ k) i = nth x0 (take p u) (i %% p).
Proof.
elim: k i => // k' IH i. case: (leqP p i) => [leqpi | ltip]; last first.
  rewrite modn_small // powSkr nth_cat size_take.
  rewrite leq_eqVlt => /orP [/eqP eqpu | ltpu]; last by rewrite ltpu ltip.
  by move: ltip; rewrite -{1 2}eqpu ltnn => ->.
rewrite mulSn -ltn_subLR // => leqpu ltipSkp.
have {}IH:= (IH (i-p) leqpu ltipSkp).
move: leqpu; rewrite powSkr nth_cat size_take leq_eqVlt => /orP [/eqP eqpu | ltpu].
  rewrite eqpu in leqpi; rewrite eqpu ltnn (leq_gtF leqpi).
  by rewrite eqpu in IH; rewrite IH -(modnDr (i - |u|`) |u|`) addnC subnKC.
by rewrite ltpu (leq_gtF leqpi) IH -(modnDr (i - p) p) addnC subnKC.
Qed.

Lemma nth_period_modE w p i x0 :
  period w p -> i < |w|` ->
  nth x0 w (i %% p) = nth x0 w i.
Proof.
move=> Hper lt_iw; case: p Hper => [|p'] Hper; first by rewrite modn0.
have eq_i := divn_eq i p'.+1.
move: eq_i; move: (i %/ p'.+1) (i %% p'.+1) => q r eq_i.
move: i eq_i lt_iw; elim: q => [|q IH] i eq_i lt_iw.
  by rewrite mul0n add0n in eq_i; rewrite eq_i.
set i' := q * p'.+1 + r.
have eq_i' : i = i' + p'.+1 by rewrite eq_i /i' mulSn -addnA addnC.
rewrite eq_i'.
have cc: i' + p'.+1 < size w by rewrite -eq_i'.
move/periodP: Hper => [_ Hper]. move: (Hper i' x0 cc) => <-.
rewrite (IH i')//. apply: leq_ltn_trans cc. by rewrite leq_addr. 
Qed.

Definition fullperiod u p := (0 < p) && (take p u ^ (|u|` %/ p) == u).

Lemma fullperiodE u p :
  fullperiod u p = (p %| |u|`) && period u p.
Proof.
rewrite /fullperiod.
case: p u => [| p'] [| a u'] //; set u := a :: u'; set p := p'.+1.
case: (leqP p |u|`) => leqpu; last first.
  by rewrite (@gtnNdvd |u|` p) // [in LHS]divn_small //=.
move: leqpu; rewrite leq_eqVlt => /orP [/eqP -> | ltpu].
  by rewrite dvdnn period_size // divnn /u /= take_size pow1 /u eqxx.
apply/idP/idP. move/andP=> [lt0p /eqP <-].
  apply/andP; split; first by rewrite size_pow size_take ltpu dvdn_mull.
  have ?: 0 < |u|` %/ p by rewrite divn_gt0 // ltnW.
  have {3}->: p = |take p u|` by rewrite size_take ltpu.
  by rewrite -[|u|` %/ p]prednK // period_size_pow.
move/andP=> [/dvdnP [k dvdpu] periodpu].
have ?: p %| |u|` by rewrite dvdpu dvdn_mull. 
apply/eqP/(@eq_from_nth _ a).
  by rewrite size_pow size_take ltpu divnK // dvdpu dvdn_mull.
move=> i; rewrite size_pow size_take ltpu divnK // => ltiu.
have /and3P[? ? ?]: [&& (0 < p), (p <= |u|`) & (i < k * p)].
  by rewrite /p ltn0Sn ltnW// - dvdpu.
have Hi_div := (divn_eq i p).
have ?: i %% p + i %/ p * p < |u|` by rewrite addnC -Hi_div.
rewrite dvdpu mulnK// nth_take_pow_mod//.
by rewrite {2}Hi_div addnC -nth_period_muln// nth_take// ltn_pmod.
Qed.

Lemma fullperiodW u p : fullperiod u p -> period u p.
Proof. by rewrite fullperiodE => /andP[]. Qed.

Lemma period_eq_mod w p i j x0 : i < |w|` -> j < |w|` ->
  period w p ->
  i %% p = j %% p -> 
  nth x0 w i = nth x0 w j.
Proof.
move=> ? ? ? eq_mod.
rewrite -(@nth_period_modE _ p)//.
by rewrite -[in RHS](@nth_period_modE _ p)// eq_mod.
Qed.

Definition size_proot u := (find (fullperiod u) (iota 1 |u|`)).+1.

Lemma size_prootE u : (find (fullperiod u) (iota 1 |u|`)).+1 = size_proot u.
Proof. by []. Qed.

Definition proot u := take (size_proot u) u.

Lemma has_fullperiod_iota u : 0 < |u|` -> has (fullperiod u) (iota 1 |u|`).
Proof.
move=> E. apply/hasP; exists |u|`; first by rewrite mem_iota E add1n ltnSn.
by rewrite fullperiodE period_size// dvdnn.
Qed.

Lemma leq_size_proot u : 0 < |u|` -> size_proot u <= |u|`.
Proof.
case: u => [//| a u'] _; rewrite /size_proot.
by rewrite -{2}[|a :: u'|`](size_iota 1) -has_find has_fullperiod_iota.
Qed.

Lemma size_proot_size u : 0 < |u|` -> |proot u|` = size_proot u.
Proof. by case: u => [//| a u']; rewrite /proot size_takel// leq_size_proot. Qed.

Lemma lt_size_proot u : 0 < |u|` -> 0 < |proot u|`.
Proof. by move=> ?; rewrite size_proot_size. Qed.

Lemma proot_eq0F u : 0 < |u|` -> (proot u == eps) = false.
Proof. move=> lt0u. rewrite -size_eq0 size_proot_size//. Qed.

Lemma fullperiod_size_proot u : 0 < |u|` ->
  fullperiod u |proot u|`.
Proof.
move=> lt0u.
have Hhas := (has_fullperiod_iota lt0u).
have ? : find (fullperiod u) (iota 1 |u|`) < |u|`.
  by rewrite has_find size_iota in Hhas.
have Hnth := nth_find 0 Hhas.
by rewrite nth_iota // add1n size_prootE -size_proot_size in Hnth.
Qed.

Lemma fullperiod_max u p : 0 < |u|` -> 
  fullperiod u p -> p <= |u|`.
Proof. by move=> ?; rewrite fullperiodE => /andP[? _]; exact: dvdn_leq. Qed.

Lemma fullperiod_min u p : 0 < |u|` ->
  fullperiod u p -> |proot u|` <= p.
Proof.
case: p (leqP |proot u|` p) => [| p'] [| + lt0u fperiod] //.
have ? := fullperiod_max lt0u fperiod.
rewrite size_proot_size// /size_proot ltnS => /(before_find 0).
by rewrite nth_iota// add1n fperiod.
Qed.

Lemma prootK u : 0 < |u|` ->
  (proot u) ^ (|u|` %/ |proot u|`) = u.
Proof.
move=> lt0u.
have /andP[_ /eqP?] := (fullperiod_size_proot lt0u).
have ? := leq_size_proot lt0u.
by rewrite /proot -size_proot_size// size_takel// size_proot_size.
Qed.

Lemma primP u : 0 < |u|` ->
  reflect (forall v k, u = v ^ k -> k = 1) (u == proot u).
Proof.
move=> lt0u; apply/(iffP idP); last first.
  move=> prim; have /esym eq_u:= prootK lt0u.
  have {}prim:= prim (proot u) (|u|` %/ |proot u|`) eq_u.
  by move: prim eq_u=> ->; rewrite pow1=> /eqP.
move/eqP=> eq_proot v k eq_u.
have /andP[lt0v lt0k]: (0 < |v|`) && (0 < k). move/(congr1 size): eq_u lt0u.
  by rewrite -muln_gt0 size_pow mulnC => ->. 
have Htake: take |v|` u = v. move: lt0k; rewrite {}eq_u.
  by case: k => [//| k' _]; rewrite powSkr take_size_cat.
have Hfperiod: fullperiod u |v|`. rewrite /fullperiod Htake {1}eq_u.
  by move/eqP: eq_u; rewrite size_pow -muln_divA// divnn lt0v/= muln1 eq_sym.
have:= (fullperiod_min lt0u Hfperiod).
rewrite -eq_proot eq_u size_pow -{2}[|v|`]mul1n leq_pmul2r// => leqk1.
by apply/eqP; rewrite eqn_leq lt0k leqk1.  
Qed.

Lemma dvd_size_proot u : 0 < |u|` -> |proot u|` %| |u|`.
Proof. move=> ?; rewrite -{2}[u]prootK// size_pow dvdn_mull//. Qed.

Lemma proot_len_gt0 u : 0 < |u|` -> 0 < |proot u|`.
Proof. by move=> ?; rewrite size_proot_size// /size_proot -[u]prootK. Qed.

End PowerPeriodRoot.