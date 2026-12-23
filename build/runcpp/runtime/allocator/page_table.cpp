#include "./page_table.h"

#include "./alloc.h"

namespace ᐸRuntimeᐳ
{
	PageTable::PageTable(): 
		root(nullptr), 
		last_insert_page(nullptr), last_contains_page(nullptr),
		last_insert_path(0), last_contains_path(0)
	{
		this->root = (void**)g_support_page_manager.allocate();
	}

	//
	// not the biggest fan here, as it seems to be just the same piece of code with
	// two changes used twice
	// is there any way i can make some sorta iterator through the page table so
	// i dont duplicate myself?
	//

	void PageTable::insertSlow(uintptr_t addr)
	{
		size_t shift = PageTable::VIRTUAL_ADDR_SIZE - PageTable::BITS_PER_LEVEL;
		size_t idx = PageTable::index(addr, shift);

		void** itr = this->root;
		for(size_t i = PageTable::NLEVELS - 1; i > 0; i--) {
			if(itr[idx] == nullptr) {
				itr[idx] = g_support_page_manager.allocate();
			}

			itr = (void**)itr[idx];
			shift -= PageTable::BITS_PER_LEVEL;
			idx = PageTable::index(addr, shift);
		}

		this->last_insert_page = itr;
		this->last_insert_path = addr >> GC_BITS_IN_ADDR_FOR_PAGE;

		itr[idx] = (void*)1;
	}

	bool PageTable::containsSlow(uintptr_t addr)
	{
		const uintptr_t naddr = (uintptr_t)addr;
		size_t shift = PageTable::VIRTUAL_ADDR_SIZE - PageTable::BITS_PER_LEVEL;
		size_t idx = PageTable::index(naddr, shift);
		
		void** itr = this->root;
		for(size_t i = PageTable::NLEVELS - 1; i > 0; i--) {
			if(itr[idx] == nullptr) {
				return false;
			}

			itr = (void**)itr[idx];
			shift -= PageTable::BITS_PER_LEVEL;
			idx = PageTable::index(naddr, shift);
		}
		
		// although there is an early return path, we want to store the last
		// full path taken (down to the last page) as this is the most expensive
		this->last_contains_page = itr;
		this->last_contains_path = addr >> GC_BITS_IN_ADDR_FOR_PAGE;

		return itr[idx] == (void*)1;
	}
}
