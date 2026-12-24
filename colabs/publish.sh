#!/usr/bin/env bash
# Coalescent Labs: build, test and publish our sbe-tool. The version is the one in version.txt.
#   colabs/publish.sh            dry run, publishes to build/colabs-maven
#   colabs/publish.sh --publish  publishes to GitHub Packages (a version cannot be overwritten)
set -euo pipefail
cd "$(dirname "$0")/.."

version=$(<version.txt)
[[ $version =~ ^[0-9.]+-colabs-[0-9]+$ ]] || { echo "version.txt: '$version' is not <upstream>-colabs-<n>" >&2; exit 1; }

case "${1:-}" in
  "")
    export COLABS_MAVEN_URL="file://$PWD/build/colabs-maven" ;;
  --publish)
    export COLABS_MAVEN_URL=https://maven.pkg.github.com/coalescent-labs/mvn-artifacts
    [[ -z $(git status --porcelain) ]] || { echo "Uncommitted changes" >&2; exit 1; }
    git fetch -q origin
    [[ -n $(git branch -r --contains HEAD) ]] || { echo "HEAD is not pushed" >&2; exit 1; } ;;
  *)
    echo "Usage: $0 [--publish]" >&2; exit 1 ;;
esac

echo "sbe-tool $version ($(git rev-parse --short HEAD)) -> $COLABS_MAVEN_URL"
# signing is for Maven Central only
./gradlew -I colabs/publish.init.gradle :sbe-tool:checkstyleMain :sbe-tool:test \
  :sbe-tool:publishSbePublicationToColabsRepository -x :sbe-tool:signSbePublication --console=plain
