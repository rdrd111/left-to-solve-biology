# PR 590 — contrôle réel des maxima

Travail de rdrd111 avec OpenAI Codex. Le fichier RealTube.lean prolonge EventSecond.lean.

RealTube.stay démontre par premier contact que les bornes strictes des vitesses sur un rectangle enferment la trajectoire dans ce rectangle pour tous les temps situés à distance au plus r du centre, avec c-r positif. RealTube.slope applique le théorème des accroissements finis à la dérivée de la fonction événement. RealTube.correct traite les inégalités de la section 4.5 en temps réel. RealTube.isolation exploite la marge entre 0,002 et 0,00199. TubeTest.sound déduit les obligations de PeakTest de bornes sur des états, avec lecture uniquement aux zéros de la fonction événement.

global_from_tubes reste conditionnel. Les encadrements des états centraux, des vitesses et des dérivées, les contrôles du jacobien de retour et les autres groupes de la PR restent à fournir pour les subdivisions effectives. La preuve ne valide ni le code C++ ni les calculs complexes, et la plage voisine du seuil est distincte.

Depuis le dossier extrait, exécuter lake update puis lake exe cache get puis lake env sh check.sh. Le journal tubecheck.log correspond à la compilation de RealTube.lean sur les dépendances locales déjà compilées. Le script reconstruit les modules dans l’ordre.
