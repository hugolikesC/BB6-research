#!/bin/sh
set -eu
cd "$(dirname "$0")"
for module in ChampionCore ChampionCounters ChampionMacros ChampionStages Champion \
              ChampionHeight ChampionBounds ChampionSums ChampionTime ChampionModulo \
              ChampionBits ChampionDecimal ChampionC ChampionFamily ChampionSurvey
do
  echo "Checking $module"
  ./runLean.sh "$module"
done
python3 -m unittest -v test_champion
