(function () {
  // The directory shows the topics in batches, so that the page answers at once:
  // only the cards on screen are built and typeset, the next batch comes as the reader scrolls.
  const BATCH = 60;
  window.addEventListener('DOMContentLoaded', function () {
    const data = window.GLN_TOPICS_DATA || [];
    const elSearch = document.getElementById('f-search');
    const elPrefix = document.getElementById('f-prefix');
    const elStatus = document.getElementById('f-status');
    const elPrio = document.getElementById('f-prio');
    const elResult = document.getElementById('f-result');
    const elSummary = document.getElementById('dir-summary');
    const elList = document.getElementById('dir-list');

    const params = new URLSearchParams(window.location.search);
    if (params.get('q')) elSearch.value = params.get('q');
    if (params.get('prefix')) elPrefix.value = params.get('prefix');
    if (params.get('status')) elStatus.value = params.get('status');
    if (params.get('prio')) elPrio.value = params.get('prio');
    if (params.get('result')) elResult.value = params.get('result');

    const UPSTREAM_TREE = elList.dataset.upstreamTree;

    function prioBadge(p) {
      if (!p) return '';
      return '<span class="badge badge-p' + p + '">Priority ' + p + '</span>';
    }

    function card(t) {
      const statusBadge = t.mapped
        ? '<span class="badge badge-ok">Mapped</span>'
        : '<span class="badge badge-wip">In progress (MAP_1)</span>';
      const titleLink = t.mapped
        ? '<a href="' + t.map_html + '">' + t.id + ' <code>' + t.prefix + '</code></a>'
        : '<span>' + t.id + ' <code>' + t.prefix + '</code></span>';
      const upstreamPath = t.prefix === 'Challenge' ? (UPSTREAM_TREE.replace('/tree/', '/blob/') + '/Challenge.lean') : (UPSTREAM_TREE + '/' + t.prefix.replace(/\./g, '/'));
      let body = '';
      if (t.mapped) {
        body += '<div class="topic-desc" style="margin-top:0.45rem;">' + t.desc_html + '</div>';
        if (t.decls_html) body += '<div class="card-meta-row"><strong>Main declarations:</strong> <span>' + t.decls_html + '</span></div>';
        if (t.fed_html) body += '<div class="card-meta-row"><strong>Results fed:</strong> <span>' + t.fed_html + '</span></div>';
      } else {
        body += '<div class="card-meta-row"><strong>Top referenced short names in index:</strong> <span><code>' + t.top_refs + '</code></span></div>';
      }
      return (
        '<article class="topic-card" id="' + t.id + '">' +
          '<div class="card-head">' +
            '<div class="card-title">' + titleLink + '</div>' +
            '<div class="card-links">' +
              prioBadge(t.prio) + ' ' + statusBadge +
              ' <span class="mono" style="color:var(--fg-muted);">' +
                t.files.toLocaleString() + ' files · ' +
                t.lines.toLocaleString() + ' lines · ' +
                t.decls.toLocaleString() + ' decls' +
              '</span>' +
              (t.mapped ? ' · <a href="' + t.map_html + '">Read map section →</a>' : '') +
              (t.walk_html ? ' · <a href="' + t.walk_html + '">Walkthrough →</a>' : '') +
              ' · <a href="' + upstreamPath + '" target="_blank" rel="noopener">Lean source ↗</a>' +
            '</div>' +
          '</div>' +
          body +
        '</article>'
      );
    }

    function typeset(node) {
      if (window.renderMathInElement) {
        window.renderMathInElement(node, {
          delimiters: [
            { left: '$$', right: '$$', display: true },
            { left: '$', right: '$', display: false }
          ],
          ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
          throwOnError: false
        });
      }
    }

    let filtered = [];
    let shown = 0;
    const more = document.createElement('button');
    more.type = 'button';
    more.className = 'cat-tab';
    more.style.margin = '1rem auto';
    more.style.display = 'block';
    more.addEventListener('click', function () { appendBatch(BATCH); });

    function appendBatch(n) {
      const next = filtered.slice(shown, shown + n);
      if (!next.length) { updateMore(); return; }
      const box = document.createElement('div');
      box.innerHTML = next.map(card).join('\n');
      typeset(box);
      while (box.firstChild) elList.insertBefore(box.firstChild, more.parentNode === elList ? more : null);
      shown += next.length;
      updateMore();
    }

    function updateMore() {
      const left = filtered.length - shown;
      if (left > 0) {
        more.textContent = 'Show ' + Math.min(BATCH, left) + ' more (' + left.toLocaleString() + ' not shown yet)';
        if (more.parentNode !== elList) elList.appendChild(more);
      } else if (more.parentNode === elList) {
        elList.removeChild(more);
      }
    }

    function render() {
      const q = elSearch.value.trim().toLowerCase();
      const pref = elPrefix.value;
      const st = elStatus.value;
      const pr = elPrio.value;
      const res = elResult.value;
      filtered = data.filter(t => {
        if (pref && t.top !== pref) return false;
        if (st === 'mapped' && !t.mapped) return false;
        if (st === 'wip' && t.mapped) return false;
        if (pr && t.prio !== pr) return false;
        if (res && !t.res_tokens.includes(res)) return false;
        if (q && !t.search_blob.includes(q)) return false;
        return true;
      });
      let sumFiles = 0, sumLines = 0, sumDecls = 0;
      filtered.forEach(t => { sumFiles += t.files; sumLines += t.lines; sumDecls += t.decls; });
      elSummary.textContent =
        'Showing ' + filtered.length.toLocaleString() + ' of ' + data.length.toLocaleString() +
        ' topics (' + sumFiles.toLocaleString() + ' files, ' +
        sumLines.toLocaleString() + ' indexed lines, ' +
        sumDecls.toLocaleString() + ' declarations)';
      elList.innerHTML = '';
      shown = 0;
      appendBatch(BATCH);
    }

    // a link to topics.html#T123 opens at that topic
    function goToHash() {
      const m = /^#(T\d{3})$/.exec(window.location.hash);
      if (!m) return;
      const i = filtered.findIndex(t => t.id === m[1]);
      if (i < 0) return;
      if (i >= shown) appendBatch(i - shown + 1);
      const el = document.getElementById(m[1]);
      if (el) el.scrollIntoView();
    }

    let timer = null;
    function later() { clearTimeout(timer); timer = setTimeout(render, 200); }
    [elSearch].forEach(el => el.addEventListener('input', later));
    [elPrefix, elStatus, elPrio, elResult].forEach(el => el.addEventListener('change', render));

    if ('IntersectionObserver' in window) {
      new IntersectionObserver(entries => {
        entries.forEach(en => { if (en.isIntersecting) appendBatch(BATCH); });
      }, { rootMargin: '600px 0px' }).observe(more);
    }

    render();
    goToHash();
    window.addEventListener('hashchange', goToHash);
  });
})();
