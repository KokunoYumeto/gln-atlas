(function () {
  const root = document.documentElement;
  const saved = localStorage.getItem('gln_atlas_theme');
  if (saved === 'dark' || saved === 'light') {
    root.setAttribute('data-theme', saved);
  } else if (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches) {
    root.setAttribute('data-theme', 'dark');
  }

  window.addEventListener('DOMContentLoaded', function () {
    const btn = document.getElementById('theme-toggle');
    if (btn) {
      const syncLabel = () => {
        const dark = root.getAttribute('data-theme') === 'dark';
        btn.textContent = dark ? 'Light theme' : 'Dark theme';
      };
      syncLabel();
      btn.addEventListener('click', function () {
        const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
        root.setAttribute('data-theme', next);
        localStorage.setItem('gln_atlas_theme', next);
        syncLabel();
      });
    }

    // Render KaTeX formulas
    if (window.renderMathInElement) {
      window.renderMathInElement(document.body, {
        delimiters: [
          { left: '$$', right: '$$', display: true },
          { left: '$', right: '$', display: false }
        ],
        ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
        throwOnError: false
      });
    }

    // TOC sidebar live filter + scroll spy
    const tocFilter = document.getElementById('toc-filter');
    const tocLinks = Array.from(document.querySelectorAll('.toc-list a'));
    if (tocFilter && tocLinks.length) {
      tocFilter.addEventListener('input', function () {
        const q = tocFilter.value.trim().toLowerCase();
        tocLinks.forEach(a => {
          a.parentElement.style.display = (!q || a.textContent.toLowerCase().includes(q)) ? '' : 'none';
        });
      });
    }
    if (tocLinks.length && 'IntersectionObserver' in window) {
      const byId = new Map();
      tocLinks.forEach(a => {
        const h = a.getAttribute('href');
        if (h && h.startsWith('#')) byId.set(h.slice(1), a);
      });
      const obs = new IntersectionObserver(entries => {
        entries.forEach(en => {
          if (en.isIntersecting) {
            tocLinks.forEach(x => x.classList.remove('active'));
            const hit = byId.get(en.target.id);
            if (hit) hit.classList.add('active');
          }
        });
      }, { rootMargin: '-80px 0px -75% 0px' });
      byId.forEach((_, id) => {
        const el = document.getElementById(id);
        if (el) obs.observe(el);
      });
    }

    // Category filter on index.html 29 Results cards
    const catTabs = Array.from(document.querySelectorAll('.cat-tab'));
    const resCards = Array.from(document.querySelectorAll('.result-card'));
    const resSearch = document.getElementById('results-search');
    let activeCat = 'ALL';
    function filterResults() {
      const q = resSearch ? resSearch.value.trim().toLowerCase() : '';
      resCards.forEach(c => {
        const catOk = activeCat === 'ALL' || c.dataset.cat === activeCat;
        const qOk = !q || c.textContent.toLowerCase().includes(q);
        c.style.display = (catOk && qOk) ? '' : 'none';
      });
    }
    catTabs.forEach(t => {
      t.addEventListener('click', function () {
        catTabs.forEach(x => x.classList.remove('active'));
        t.classList.add('active');
        activeCat = t.dataset.cat;
        filterResults();
      });
    });
    if (resSearch) resSearch.addEventListener('input', filterResults);
  });
})();
