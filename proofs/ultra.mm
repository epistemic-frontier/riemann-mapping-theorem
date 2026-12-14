${
  rmrtuf.1 $e |- ( ph -> B e. _V ) $.
  rmrtuf.2 $e |- ( ph -> J e. ( TopOn ` B ) ) $.
  rmrtuf.3 $e |- ( ph -> J e. Comp ) $.
  rmrtuf.4 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmrtuf.5 $e |- ( ph -> P : NN --> B ) $.
${
  $d z f $.
  $d z ph $.
  $d z J $.
  $d z B $.
  $d z P $.
  $d z U $.
  $d f ph $.
  $d f J $.
  $d f B $.
  $d f P $.
  $d f U $.
  $( Under the axiom of choice a pushed-forward ultrafilter on a compact space
    has a limit in the space. $)
  rmrtuflim $p |- ( ph -> E. z e. B z e. ( J fLim ( ( B FilMap P ) ` U ) ) )
    $=
    wph vz cv cB wcel vz cv cJ cU cB cP cfm co cfv cflim co wcel wa vz wex vz
      cv cJ cU cB cP cfm co cfv cflim co wcel vz cB wrex wph vz cv cJ cU cB cP
      cfm co cfv cflim co wcel vz wex vz cv cB wcel vz cv cJ cU cB cP cfm co
      cfv cflim co wcel wa vz wex wph cJ cU cB cP cfm co cfv cflim co c0 wne
      vz cv cJ cU cB cP cfm co cfv cflim co wcel vz wex wph cJ vf cv cflim co
      c0 wne cJ cU cB cP cfm co cfv cflim co c0 wne vf cB cufil cfv cU cB cP
      cfm co cfv vf cv cU cB cP cfm co cfv wceq cJ vf cv cflim co cJ cU cB cP
      cfm co cfv cflim co c0 vf cv cU cB cP cfm co cfv cJ cflim oveq2 neeq1d
      wph cJ ccmp wcel cJ vf cv cflim co c0 wne vf cB cufil cfv wral rmrtuf.3
      wph cB cufl wcel cJ cB ctopon cfv wcel cJ ccmp wcel cJ vf cv cflim co c0
      wne vf cB cufil cfv wral wb wph cB cvv cufl rmrtuf.1 wac cufl cvv wceq
      axac3 acufl ax-mp eleqtrrdi rmrtuf.2 vf cJ cB ufilcmp syl2anc mpbid wph
      cB cvv wcel cU cn cufil cfv wcel cn cB cP wf cU cB cP cfm co cfv cB
      cufil cfv wcel rmrtuf.1 rmrtuf.4 rmrtuf.5 cvv cP cU cB cn fmufil syl3anc
      rspcdva vz cJ cU cB cP cfm co cfv cflim co n0 sylib wph vz cv cJ cU cB
      cP cfm co cfv cflim co wcel vz cv cB wcel vz cv cJ cU cB cP cfm co cfv
      cflim co wcel wa vz wph vz cv cJ cU cB cP cfm co cfv cflim co wcel vz cv
      cB wcel vz cv cJ cU cB cP cfm co cfv cflim co wcel wa wph vz cv cJ cU cB
      cP cfm co cfv cflim co wcel wa vz cv cB wcel vz cv cJ cU cB cP cfm co
      cfv cflim co wcel wph vz cv cJ cU cB cP cfm co cfv cflim co wcel wa vz
      cv cJ cuni cB vz cv cJ cU cB cP cfm co cfv cflim co wcel vz cv cJ cuni
      wcel wph vz cv cU cB cP cfm co cfv cJ cJ cuni cJ cuni eqid flimelbas
      adantl wph cB cJ cuni wceq vz cv cJ cU cB cP cfm co cfv cflim co wcel
      wph cJ cB ctopon cfv wcel cB cJ cuni wceq rmrtuf.2 cB cJ toponuni syl
      adantr eleqtrrd wph vz cv cJ cU cB cP cfm co cfv cflim co wcel simpr jca
      ex eximdv mpd vz cv cJ cU cB cP cfm co cfv cflim co wcel vz cB df-rex
      sylibr $.
$}

${
  $d x ph $.
  $d x J $.
  $d x B $.
  $d x P $.
  $d x U $.
  $d x Z $.
  $d x V $.
  rmrtuf.6 $e |- ( ph -> Z e. ( J fLim ( ( B FilMap P ) ` U ) ) ) $.
  rmrtuf.7 $e |- ( ph -> V e. J ) $.
  rmrtuf.8 $e |- ( ph -> Z e. V ) $.
  $( The inverse image of every open neighbourhood of the limit belongs to the
    original ultrafilter. $)
  rmrtufpre $p |- ( ph -> ( `' P " V ) e. U ) $=
    wph cP vx cv cima cV wss vx cU wrex cP ccnv cV cima cU wcel wph cV cB wss
      cP vx cv cima cV wss vx cU wrex wph cV cU cB cP cfm co cfv wcel cV cB
      wss cP vx cv cima cV wss vx cU wrex wa wph cZ cJ cU cB cP cfm co cfv
      cflim co wcel cV cZ csn cJ cnei cfv cfv wcel cV cU cB cP cfm co cfv wcel
      rmrtuf.6 wph cJ ctop wcel cV cJ wcel cZ cV wcel cV cZ csn cJ cnei cfv
      cfv wcel wph cJ cB ctopon cfv wcel cJ ctop wcel rmrtuf.2 cB cJ topontop
      syl rmrtuf.7 rmrtuf.8 cZ cJ cV opnneip syl3anc cZ cU cB cP cfm co cfv cJ
      cV flimnei syl2anc wph cB cvv wcel cU cn cfbas cfv wcel cn cB cP wf cV
      cU cB cP cfm co cfv wcel cV cB wss cP vx cv cima cV wss vx cU wrex wa wb
      rmrtuf.1 wph cU cn cfil cfv wcel cU cn cfbas cfv wcel wph cU cn cufil
      cfv wcel cU cn cfil cfv wcel rmrtuf.4 cU cn ufilfil syl cU cn filfbas
      syl rmrtuf.5 vx cV cU cvv cP cB cn elfm syl3anc mpbid simprd wph cP vx
      cv cima cV wss cP ccnv cV cima cU wcel vx cU wph vx cv cU wcel wa cP vx
      cv cima cV wss wa cU cn cfil cfv wcel vx cv cU wcel cP ccnv cV cima cn
      wss vx cv cP ccnv cV cima wss w3a cP ccnv cV cima cU wcel wph cU cn cfil
      cfv wcel vx cv cU wcel cP vx cv cima cV wss wph cU cn cufil cfv wcel cU
      cn cfil cfv wcel rmrtuf.4 cU cn ufilfil syl ad2antrr wph vx cv cU wcel
      wa cP vx cv cima cV wss wa vx cv cU wcel cP ccnv cV cima cn wss vx cv cP
      ccnv cV cima wss wph vx cv cU wcel cP vx cv cima cV wss simplr wph cP
      ccnv cV cima cn wss vx cv cU wcel cP vx cv cima cV wss wph cP ccnv crn
      cP ccnv cV cima cn cP ccnv cV imassrn wph cP ccnv crn cP cdm cn cP rncnv
      wph cn cB cP rmrtuf.5 fdmd eqtrid sseqtrid ad2antrr wph vx cv cU wcel wa
      cP vx cv cima cV wss wa cP vx cv cima cV wss vx cv cP ccnv cV cima wss
      wph vx cv cU wcel wa cP vx cv cima cV wss simpr wph vx cv cU wcel wa cP
      vx cv cima cV wss wa cP wfun vx cv cP cdm wss cP vx cv cima cV wss vx cv
      cP ccnv cV cima wss wb wph cP wfun vx cv cU wcel cP vx cv cima cV wss
      wph cn cB cP rmrtuf.5 ffund ad2antrr wph vx cv cU wcel wa cP vx cv cima
      cV wss wa vx cv cn cP cdm wph vx cv cU wcel wa cP vx cv cima cV wss wa
      cU cn cfil cfv wcel vx cv cU wcel vx cv cn wss wph cU cn cfil cfv wcel
      vx cv cU wcel cP vx cv cima cV wss wph cU cn cufil cfv wcel cU cn cfil
      cfv wcel rmrtuf.4 cU cn ufilfil syl ad2antrr wph vx cv cU wcel cP vx cv
      cima cV wss simplr vx cv cU cn filelss syl2anc wph cP cdm cn wceq vx cv
      cU wcel cP vx cv cima cV wss wph cn cB cP rmrtuf.5 fdmd ad2antrr
      sseqtrrd vx cv cV cP funimass3 syl2anc mpbid 3jca vx cv cP ccnv cV cima
      cU cn filss syl2anc rexlimdva2 mpd $.
$}

$}
