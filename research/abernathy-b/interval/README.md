# Une boîte mobile pour une famille de cycles périodiques

Preuve Lean par rdrd111 avec OpenAI Codex (GPT-6). Extension locale de la partie (b) du problème d’Abernathy. Ce dossier est autonome et distinct du candidat #11501.

## Résultat

Pour chaque réel N du segment fermé

    [0.000819194611125581390411, 0.00081919461114328139041133]

le paramètre est strictement compris entre zéro et le premier seuil N₀. Il existe une solution périodique strictement positive et non constante de période comprise entre 1 et 16. L’orbite attire toute solution non négative issue d’un ouvert contenant l’orbite. La stabilité modulo phase est établie au point de départ choisi.

Le théorème principal est `AGlob.Entry.Rotor.Family.Big.family_cycles` à la fin de `Extended.lean`. Il prend comme centre C = 819194611143281390411 / 10²⁴ et utilise le segment [C − 177/10¹⁶, C + 33/10²⁶]. Les assertions sont ponctuelles en N. Elles ne démontrent ni unicité globale du cycle, ni continuité de la branche, ni attraction à partir de toutes les conditions initiales de la conjecture. Le segment reste très proche du seuil et ne touche aucune extrémité de (0,N₀).

## Vérifier

Avec Elan, Lake et sha256sum disponibles, depuis le dossier extrait

```sh
lake update
lake exe cache get
lake env sh check.sh
```

Le projet fixe Lean 4.33.1 et la révision 0df444a360eaa60ab8c11dca51a86af692955474 de Mathlib. Le journal Extended.log vient de la compilation directe avec ces dépendances déjà installées. L’audit final doit mentionner uniquement propext, Classical.choice et Quot.sound. Les avertissements sur l’emploi de la tactique <;> concernent le style.

## Comment lire la preuve

* La paramétrisation dans la section Family.Big utilise s ∈ [1/400000, 1] et N(s) = C + d(1 − 40000000000 s²). Le rationnel d est défini par gap / Seed.den. La preuve borne N₀ indépendamment, puis couvre le segment annoncé par le théorème des valeurs intermédiaires.
* Le rayon du repère est celui du cas ponctuel multiplié par 200000 s. Le lemme splitD extrait le facteur s de la dérivée angulaire. Le taux radial σ est également factorisé. Le lemme valid établit 3 × 10⁻¹² s² ≤ σ ≤ 5 × 10⁻¹² s². Cette estimation conserve un taux strictement positif même au bord où s est petit.
* Huit résolutions numériques ont servi à proposer les coefficients par interpolation en s², en séparant les termes pairs et impairs. La trajectoire approchée est de degré au plus quatorze en s. Lean contrôle les coefficients rationnels par calcul dans le noyau. Les tests portent simultanément sur tous les angles et tous les s du segment.
* Les bornes sont 10⁻⁶⁸ pour le résidu de l’équation, 10⁻³¹ pour le résidu radial et 1/4000 pour chacune des deux directions stables. La borne 35 sur la norme de l’inverse dans mat_bound et la constante de Lipschitz 51/10⁵ dans rem_lip permettent de majorer la correction et sa constante de Lipschitz par 1/50. Le reste de la preuve établit la contraction en un tour et revient au temps physique.

Le résultat prolonge le travail de rdrd111 sur le seuil et les solutions globales. Les définitions du modèle suivent la PR #10 de brightburrow et le calcul du polynôme caractéristique suit la PR #219 de Sy-Zhang.
